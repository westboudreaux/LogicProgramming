import unittest

import logical
from logical import Predicate, HornClause, KnowledgeBase, Rete




class Tests(unittest.TestCase):
    def test_unify(self):
        p = Predicate("prop", ["?x", "b"])
        q = Predicate("prop", ["a", "?y"])
        self.assertTrue(p.can_unify(q))
        self.assertEqual(p.unify(q), {'?x': 'a', '?y': 'b'})

    def test_bad_unify_conflicting_variables(self):
        p = Predicate("prop", ["a", "b"])
        q = Predicate("prop", ["a", "c"])
        self.assertTrue(p.can_unify(q))
        self.assertEqual(None, p.unify(q))

    def test_bad_unify_mismatch_name(self):
        p = Predicate("prop", ["?x", "b"])
        q = Predicate("drop", ["a", "?y"])
        self.assertFalse(p.can_unify(q))

    def test_bad_unify_mismatch_params(self):
        p = Predicate("prop", ["?x", "b"])
        q = Predicate("prop", ["a"])
        self.assertFalse(p.can_unify(q))

    def test_bad_unify_repeated_param(self):
        p = Predicate("prop", ["?a", "?a"])
        q = Predicate("prop", ["x", "y"])
        self.assertTrue(p.can_unify(q))
        self.assertNotEqual(p.bind(p.unify(q)), q)

    def test_bind(self):
        p = Predicate("prop", ["?x", "?y"])
        bindings = {'?x': 'a', '?y': 'b'}
        self.assertTrue(p.can_bind(bindings))
        bound = p.bind(bindings)
        self.assertEqual(Predicate("prop", ["a", "b"]), bound)
        self.assertEqual(str(bound), "prop a b")

    def test_bad_bind_missing_param(self):
        p = Predicate("prop", ["?x", "?y"])
        bindings = {'?x': 'a'}
        self.assertFalse(p.can_bind(bindings))

    def test_bound_horn_clause_1(self):
        h = logical.parse("enemies ?a ?c <- enemies ?a ?b; allies ?b ?c")
        b = h.bound_from_precondition(logical.parse("allies spider-man daredevil"))[0]
        target = logical.parse("enemies ?a daredevil <- enemies ?a spider-man; allies spider-man daredevil")
        self.assertEqual(b, target)

    def test_bound_horn_clause_2(self):
        h = logical.parse("allies ?a ?c <- allies ?a ?b; allies ?b ?c")
        hs = h.bound_from_precondition(logical.parse("allies spider-man daredevil"))
        targets = [
            logical.parse("allies ?a daredevil <- allies ?a spider-man; allies spider-man daredevil"),
            logical.parse("allies spider-man ?c <- allies spider-man daredevil; allies daredevil ?c")
        ]
        self.assertEqual(sorted(hs), sorted(targets))

    def test_rete(self):
        r = Rete()
        hc1 = logical.parse("p1 ?a <- p2 ?a; p3 ?a ?b")
        hc2 = logical.parse("p1 ?a <- p4 ?a ?b; p5 ?a ?b")
        hc3 = logical.parse("p2 ?b <- p3 ?a ?b")
        r.add_clause(hc1)
        r.add_clause(hc2)
        r.add_clause(hc3)
        self.assertTrue(r.clauses_for(logical.parse("p2 x")) == [hc1])
        self.assertTrue(r.clauses_for(logical.parse("p3 x y")) == [hc1, hc3])
        self.assertTrue(r.clauses_for(logical.parse("p4 x y")) == [hc2])

    def test_parse_1(self):
        line = "allies ?a ?c <- allies ?a ?b; allies ?b ?c"
        target = HornClause(Predicate("allies", ["?a", "?c"]),
                            [Predicate("allies", ["?a", "?b"]), Predicate("allies", ["?b", "?c"])])
        self.assertEqual(logical.parse(line), target)
        self.assertEqual(line, str(logical.parse(line)))

    def test_courses_base_1(self):
        kb = KnowledgeBase('courses_taken_domain.txt')
        kb.add_facts('courses_taken_1.txt')
        self.assertFalse(kb.is_true(logical.parse("can_take CSCI_151")))
        kb.propagate_forward()
        target = [logical.parse(f"can_take {course}") for course in ["CSCI_150", "CSCI_151", "CSCI_235", "CSCI_270", "MATH_130", "MATH_240"]]
        self.assertEqual(target, kb.all_bindings_for("can_take"))
        self.assertTrue(kb.is_true(logical.parse("taken CSCI_150")))
        self.assertEqual(7, kb.num_facts())

    def test_courses_base_2(self):
        kb = KnowledgeBase('courses_taken_domain.txt')
        kb.add_facts('courses_taken_2.txt')
        before = [logical.parse(p) for p in [
            "can_take CSCI_150",
            "can_take MATH_130",
            "can_take MATH_240",
            "taken CSCI_150",
            "taken CSCI_151",
            "taken CSCI_335",
            "taken CSCI_370",
            "taken CSCI_380"
        ]]
        self.assertEqual(before, kb.all_predicates())
        kb.propagate_forward()
        after = [logical.parse(p) for p in [
            "can_take CSCI_150",
            "can_take CSCI_151",
            "can_take CSCI_235",
            "can_take CSCI_270",
            "can_take CSCI_320",
            "can_take CSCI_322",
            "can_take CSCI_335",
            "can_take CSCI_340",
            "can_take CSCI_352",
            "can_take CSCI_360",
            "can_take CSCI_370",
            "can_take CSCI_410",
            "can_take MATH_130",
            "can_take MATH_240",
            "taken CSCI_150",
            "taken CSCI_151",
            "taken CSCI_335",
            "taken CSCI_370",
            "taken CSCI_380",
            "took_complex",
            "took_end_user",
            "took_math"
        ]]
        self.assertEqual(after, kb.all_predicates())

    def test_heroes_base_1(self):
        kb = KnowledgeBase('heroes_domain.txt')
        kb.add_facts('heroes_1.txt')
        before = [logical.parse(p) for p in ["allies daredevil spider-man", "allies spider-man iron-man", "enemies kingpin daredevil"]]
        self.assertEqual(before, kb.all_predicates())
        kb.propagate_forward()
        after = [logical.parse(p) for p in [
            "allies daredevil daredevil", # Remove for Level 3
            "allies daredevil iron-man",
            "allies daredevil spider-man",
            "allies iron-man daredevil",
            "allies iron-man iron-man", # Remove for Level 3
            "allies iron-man spider-man",
            "allies spider-man daredevil",
            "allies spider-man iron-man",
            "allies spider-man spider-man", # Remove for Level 3
            "enemies daredevil kingpin",
            "enemies iron-man kingpin",
            "enemies kingpin daredevil",
            "enemies kingpin iron-man",
            "enemies kingpin spider-man",
            "enemies spider-man kingpin"
        ]]
        self.assertEqual(after, kb.all_predicates())

    def test_heroes_base_2(self):
        kb = KnowledgeBase('heroes_domain.txt')
        kb.add_facts('heroes_2.txt')
        before = [logical.parse(p) for p in [
            "allies daredevil stick",
            "enemies daredevil stick",
            "enemies kingpin daredevil"
        ]]
        self.assertEqual(before, kb.all_predicates())
        kb.propagate_forward()
        after = [logical.parse(p) for p in [
            "allies daredevil daredevil", # Remove for Level 3
            "allies daredevil stick",
            "allies stick daredevil",
            "allies stick stick", # Remove for Level 3
            "enemies daredevil daredevil", # Remove for Level 3
            "enemies daredevil kingpin",
            "enemies daredevil stick",
            "enemies kingpin daredevil",
            "enemies kingpin stick",
            "enemies stick daredevil",
            "enemies stick kingpin",
            "enemies stick stick", # Remove for Level 3
            "uncertain daredevil daredevil", # Remove for Level 3
            "uncertain daredevil stick",
            "uncertain stick daredevil",
            "uncertain stick stick" # Remove for Level 3
        ]]
        self.assertEqual(after, kb.all_predicates())

if __name__ == '__main__':
    unittest.main()