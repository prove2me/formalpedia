-- Prove2me | solution 1 for InterdepComplexity.needsQueries_of_sensitive_entries
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T21:46:58.926603+00:00
-- url     : https://prove2.me/submissions/2cff6fc8-e3b1-4552-8a71-ea521860806f

import Mathlib
import Definitions.hex_cf.hex_11.Def_InterdepComplexity_Model
import Definitions.hex_ae.hex_f5.Def_InterdepComplexity_QueryTrees

namespace InterdepComplexity

/-- The list of queries made by `T` against the oracle `O`. -/
def QueryTree.pathQ {Q R : Type} (O : Q → ℚ) : QueryTree Q R → List Q
  | .leaf _ => []
  | .query q next => q :: (next (O q)).pathQ O

theorem QueryTree.pathQ_length {Q R : Type} (O : Q → ℚ) :
    ∀ T : QueryTree Q R, (T.pathQ O).length = T.numQueries O
  | .leaf _ => rfl
  | .query q next => by
      simp [QueryTree.pathQ, QueryTree.numQueries, QueryTree.pathQ_length O (next (O q))]

theorem QueryTree.eval_eq_of_agree {Q R : Type} (O O' : Q → ℚ) :
    ∀ T : QueryTree Q R, (∀ q ∈ T.pathQ O, O q = O' q) → T.eval O = T.eval O'
  | .leaf _, _ => rfl
  | .query q next, h => by
      have hq : O q = O' q := h q (by simp [QueryTree.pathQ])
      have := QueryTree.eval_eq_of_agree O O' (next (O q))
        (fun q' hq' => h q' (by simp [QueryTree.pathQ, hq']))
      simp only [QueryTree.eval]
      rw [← hq]; exact this

theorem needsQueries_of_sensitive_aux {n k : ℕ} {R : Type}
    (Fam : Set (Fin n → Profile n k → ℚ))
    (Correct : (Fin n → Profile n k → ℚ) → R → Prop) (B : ℝ)
    (vbar : Fin n → Profile n k → ℚ) (hbar : vbar ∈ Fam)
    (E1 E2 : Finset (Fin n × Profile n k)) (h1 : B ≤ E1.card) (h2 : B ≤ E2.card)
    (w1 w2 : Fin n × Profile n k → (Fin n → Profile n k → ℚ))
    (hw1 : ∀ e ∈ E1, w1 e ∈ Fam ∧ ∀ q, q ≠ e → oracleOf (w1 e) q = oracleOf vbar q)
    (hw2 : ∀ e ∈ E2, w2 e ∈ Fam ∧ ∀ q, q ≠ e → oracleOf (w2 e) q = oracleOf vbar q)
    (hcorr : ∀ e1 ∈ E1, ∀ e2 ∈ E2, ∀ r, Correct (w1 e1) r → Correct (w2 e2) r → False) :
    NeedsQueries Fam Correct B := by
  intro T hT
  by_contra hcon
  push_neg at hcon
  have hq := hcon vbar hbar
  set L := T.pathQ (oracleOf vbar) with hL
  have hlen : (L.toFinset.card : ℝ) < B := by
    have : L.toFinset.card ≤ L.length := List.toFinset_card_le L
    rw [hL, QueryTree.pathQ_length] at this
    exact lt_of_le_of_lt (by exact_mod_cast this) hq
  obtain ⟨e1, he1, he1L⟩ : ∃ e ∈ E1, e ∉ L.toFinset :=
    Finset.exists_mem_notMem_of_card_lt_card (by exact_mod_cast lt_of_lt_of_le hlen h1)
  obtain ⟨e2, he2, he2L⟩ : ∃ e ∈ E2, e ∉ L.toFinset :=
    Finset.exists_mem_notMem_of_card_lt_card (by exact_mod_cast lt_of_lt_of_le hlen h2)
  have ev1 : T.eval (oracleOf (w1 e1)) = T.eval (oracleOf vbar) := by
    symm
    apply QueryTree.eval_eq_of_agree
    intro q hqL
    have hne : q ≠ e1 := by rintro rfl; exact he1L (List.mem_toFinset.mpr hqL)
    exact ((hw1 e1 he1).2 q hne).symm
  have ev2 : T.eval (oracleOf (w2 e2)) = T.eval (oracleOf vbar) := by
    symm
    apply QueryTree.eval_eq_of_agree
    intro q hqL
    have hne : q ≠ e2 := by rintro rfl; exact he2L (List.mem_toFinset.mpr hqL)
    exact ((hw2 e2 he2).2 q hne).symm
  have c1 := hT _ (hw1 e1 he1).1
  have c2 := hT _ (hw2 e2 he2).1
  rw [ev1] at c1; rw [ev2] at c2
  exact hcorr e1 he1 e2 he2 _ c1 c2

end InterdepComplexity

open InterdepComplexity in
theorem solution {n k : ℕ} {R : Type}
    (Fam : Set (Fin n → Profile n k → ℚ))
    (Correct : (Fin n → Profile n k → ℚ) → R → Prop) (B : ℝ)
    (vbar : Fin n → Profile n k → ℚ) (hbar : vbar ∈ Fam)
    (E1 E2 : Finset (Fin n × Profile n k)) (h1 : B ≤ E1.card) (h2 : B ≤ E2.card)
    (w1 w2 : Fin n × Profile n k → (Fin n → Profile n k → ℚ))
    (hw1 : ∀ e ∈ E1, w1 e ∈ Fam ∧ ∀ q, q ≠ e → oracleOf (w1 e) q = oracleOf vbar q)
    (hw2 : ∀ e ∈ E2, w2 e ∈ Fam ∧ ∀ q, q ≠ e → oracleOf (w2 e) q = oracleOf vbar q)
    (hcorr : ∀ e1 ∈ E1, ∀ e2 ∈ E2, ∀ r, Correct (w1 e1) r → Correct (w2 e2) r → False) :
    NeedsQueries Fam Correct B :=
  InterdepComplexity.needsQueries_of_sensitive_aux Fam Correct B vbar hbar E1 E2 h1 h2 w1 w2 hw1 hw2 hcorr
