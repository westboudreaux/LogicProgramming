from __future__ import annotations

from queue import Queue
from typing import List, Dict, Self
from functools import total_ordering


def is_free_var(var: str) -> bool:
    return var[0] == '?'

def replace_all_using(old: List[str], bindings: Dict[str,str]) -> List[str]:
    return [bindings[p] if p in bindings else p for p in old] if bindings is not None else old

@total_ordering
class Predicate:
    def __init__(self, name: str, params: List[str]):
        self.name = name
        self.params = params

    def has_param(self, param: str) -> bool:
        return param in self.params

    def can_unify(self, other: Self) -> bool:
        return self.name == other.name and len(self.params) == len(other.params)

    def unify(self, other: Self) -> Dict[str, str] | None:
        if self.name != other.name:
            return None
        bindings = {}
        for i in range(len(self.params)):
            if is_free_var(self.params[i]) or is_free_var(other.params[i]):
                if is_free_var(self.params[i]):
                    bindings[self.params[i]] = other.params[i]
                elif is_free_var(other.params[i]):
                    bindings[other.params[i]] = self.params[i]
            elif self.params[i] != other.params[i]: 
                return None  
        
        return bindings
    
    

    def can_bind(self, bindings: Dict[str,str]) -> bool:
        return all(p in bindings for p in self.params)

    def bind(self, bindings: Dict[str,str]) -> Self:
        return Predicate(self.name, replace_all_using(self.params, bindings))

    def is_fully_bound(self) -> bool:
        return all(not is_free_var(p) for p in self.params)

    def __hash__(self) -> int:
        return hash(self.name) + sum(hash(p) for p in self.params)

    def __eq__(self, other: Self) -> bool:
        return self.name == other.name and self.params == other.params

    def __str__(self) -> str:
        result = self.name
        for param in self.params:
            result += ' ' + param
        return result

    def __repr__(self) -> str:
        return f"Predicate('{self.name}', {self.params})"

    def __lt__(self, other: Self) -> bool:
        if self.name < other.name:
            return True
        elif self.name > other.name:
            return False
        else:
            for i in range(len(self.params)):
                if self.params[i] < other.params[i]:
                    return True
                elif self.params[i] > other.params[i]:
                    return False
            return False


@total_ordering
class HornClause:
    def __init__(self, consequent: Predicate, preconditions: List[Predicate]):
        self.preconditions = preconditions
        self.consequent = consequent

    def bound_from_precondition(self, precondition: Predicate) -> List[Self]:
        clauses = []
        for i in range(len(self.preconditions)):
            tempvar = self.preconditions[i].unify(precondition)
            if tempvar is not None:
                newpredicate = Predicate("self.consequent.bind(tempvar)", self.preconditions.bind(tempvar))

                clauses.append(newpredicate)
        # will be list of possible partially bound clauses resultant of unify testing against preconditions
        return clauses

    def __eq__(self, other: Self) -> bool:
        return self.preconditions == other.preconditions and self.consequent == other.consequent

    def __lt__(self, other: Self) -> bool:
        if self.consequent < other.consequent:
            return True
        elif self.consequent > other.consequent:
            return False
        elif len(self.preconditions) < len(other.preconditions):
            return True
        elif len(self.preconditions) > len(other.preconditions):
            return False
        else:
            for i in range(len(self.preconditions)):
                if self.preconditions[i] < other.preconditions[i]:
                    return True
                elif self.preconditions[i] > other.preconditions[i]:
                    return False
        return False

    def __str__(self) -> str:
        result = str(self.consequent) + ' <- '
        for i in range(len(self.preconditions) - 1):
            result += f"{self.preconditions[i]}; "
        return f"{result}{self.preconditions[-1]}"

    def __repr__(self):
        return f"HornClause({repr(self.consequent)}, {self.preconditions})"

    def __hash__(self) -> int:
        return hash(self.consequent) + sum(hash(p) for p in self.preconditions)


class NegativeConstraint:
    def __init__(self, p: Predicate):
        self.disallowed = p


def parse(input_line: str) -> Predicate | HornClause | NegativeConstraint | None:
    input_line = input_line.strip()
    if len(input_line) == 0 or input_line[0] == '#':
        return None
    elif "<-" in input_line:
        consequent, preconditions = input_line.split("<-")
        return HornClause(parse(consequent), [parse(pre) for pre in preconditions.split(';')])
    else:
        negated = False
        if input_line[0] == '!':
            negated = True
            input_line = input_line[1:].strip()
        name_params = input_line.split()
        p = Predicate(name_params[0], name_params[1:])
        return NegativeConstraint(p) if negated else p


class Rete:
    def __init__(self):
        self.pre2clauses = {}

    def add_clause(self, clause: HornClause):
        head = clause.consequent
        key = (head.name, len(head.params))

        if key not in self.pre2clauses:
            self.pre2clauses[key] = []
        self.pre2clauses[key].append(clause)




    def clauses_for(self, pred: Predicate) -> List[HornClause]:
        key = (pred.name, len(pred.params))
        matches = []
        for clause in self.pre2clauses.get(key, []):
            if pred.unify(clause.consequent) is not None:
                matches.append(clause)
        return matches


class PredicateSet:
    def __init__(self):
        self.predicates = {}

    def is_true(self, pred: Predicate) -> bool:
        return pred.name in self.predicates and pred in self.predicates[pred.name]

    def all_bindings_for(self, name: str) -> List[Predicate]:
        return sorted(self.predicates[name]) if name in self.predicates else []

    def all_predicates(self) -> List[Predicate]:
        result = []
        for ps in self.predicates.values():
            for p in ps:
                result.append(p)
        return sorted(result)

    def num_facts(self) -> int:
        return sum(len(self.predicates[name]) for name in self.predicates)

    def add_fact(self, fact: Predicate):
        if fact.name not in self.predicates:
            self.predicates[fact.name] = set()
        self.predicates[fact.name].add(fact)


class KnowledgeBase:
    def __init__(self, knowledge_filename: str):
        self.predicates = PredicateSet()
        self.horn_clauses = []
        self.pre2clauses = {}
        self.prohibited = PredicateSet()
        self.add_facts(knowledge_filename)

    def is_true(self, pred: Predicate) -> bool:
        return self.predicates.is_true(pred)

    def all_bindings_for(self, name: str) -> List[Predicate]:
        return self.predicates.all_bindings_for(name)

    def all_predicates(self) -> List[Predicate]:
        return self.predicates.all_predicates()

    def add_fact(self, fact: Predicate):
        self.predicates.add_fact(fact)

    def num_facts(self) -> int:
        return self.predicates.num_facts()

    def add_facts(self, filename):
        with open(filename) as f:
            for line in f:
                parsed = parse(line)
                if type(parsed) == Predicate:
                    self.add_fact(parsed)
                elif type(parsed) == NegativeConstraint:
                    self.prohibited.add_fact(parsed.disallowed)
                elif type(parsed) == HornClause:
                    self.horn_clauses.append(parsed)
                    head = parsed.consequent
                    key = (head.name, len(head.params))
                    if key not in self.pre2clauses:
                        self.pre2clauses[key] = []
                    self.pre2clauses[key].append(parsed)


    def __str__(self) -> str:
        result = ""
        for p in self.predicates.all_predicates():
            result += f"{p}\n"
        for h in self.horn_clauses:
            result += f"{h}\n"
        for f in self.prohibited.all_predicates():
            result += f"!{f}\n"
        return result

    def propagate_forward(self):
        pass

