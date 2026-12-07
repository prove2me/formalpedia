-- Prove2me | solution 1 for LawsOfForm.parentheticals_catalan
-- status  : ACCEPTED   (prove)
-- author  : @FiniteUniverse
-- created : 2026-12-07T05:57:57.913079+00:00
-- url     : https://prove2.me/submissions/711b2b9d-4265-438d-8176-15619c2e441b

import Definitions.hex_7c.hex_38.Def_LawsOfForm_Parentheticals

set_option autoImplicit false

open LawsOfForm

theorem solution :
    (∀ t : BinaryTree Unit, (parenString t).length = 2 * t.numNodes) ∧
    (∀ n : Nat, (BinaryTree.treesOfNumNodesEq n).card = catalan n) ∧
    (∀ n : Nat, catalan n = n.centralBinom / (n + 1)) ∧
    (∀ n : Nat, catalan (n + 1) = ∑ i : Fin n.succ, catalan i * catalan (n - i)) ∧
    catalan 1 = 1 ∧ catalan 2 = 2 ∧ catalan 3 = 5 ∧ catalan 4 = 14 := by
  refine ⟨fun t => ?_, BinaryTree.treesOfNumNodesEq_card_eq_catalan, catalan_eq_centralBinom_div, catalan_succ,
    catalan_one, catalan_two, catalan_three, by rw [catalan_succ]; simp [Fin.sum_univ_succ, catalan_zero, catalan_one, catalan_two, catalan_three]⟩
  induction t with
  | nil => rfl
  | node _ X Y ihX ihY =>
      simp only [parenString, List.length_append, List.length_cons, List.length_nil, ihX, ihY,
        BinaryTree.numNodes]
      omega

#print axioms solution
