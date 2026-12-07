-- Prove2me | solution 1 for MCPoise.lemma_2_2
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T11:41:03.468532+00:00
-- url     : https://prove2.me/submissions/8f6e6540-9497-4f2a-9cd7-8a807bb1659d

import Mathlib
import Definitions.hex_ed.hex_de.Def_MCPoise_JunctionLPFeasible
import Definitions.hex_a3.hex_39.Def_MCPoise_auxGraph

open MCPoise in
theorem solution (I : Inst) (L : ℕ) (x : Sym2 (Fin I.n) → ℝ) (x' : Sym2 (Fin I.n) → Fin I.k → ℝ)
    (lam : Fin I.k → Fin I.k → ℝ) (f : Fin I.k → Bool → Fin I.k → List (Fin I.n) → ℝ)
    (h : JunctionLPFeasible I L x x' lam f) :
    (I.k : ℝ) / 3 ≤ ((Dprime lam).card : ℝ) := by
  classical
  set r : Fin I.k → ℝ := fun i => ∑ j, lam i j with hr
  have hD : Dprime lam = Finset.univ.filter (fun i => 1 / 4 ≤ r i) := by
    unfold Dprime; congr
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => 1 / 4 ≤ r i) r
  have h1 : ∑ i ∈ Finset.univ.filter (fun i => 1 / 4 ≤ r i), r i ≤
      ((Finset.univ.filter (fun i => 1 / 4 ≤ r i)).card : ℝ) := by
    simpa using Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ.filter (fun i => 1 / 4 ≤ r i)) =>
      h.lam_le i)
  have h2 : ∑ i ∈ Finset.univ.filter (fun i => ¬ 1 / 4 ≤ r i), r i ≤
      ((Finset.univ.filter (fun i => ¬ 1 / 4 ≤ r i)).card : ℝ) * (1 / 4) := by
    rw [← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ (fun i hi => (not_le.mp (Finset.mem_filter.mp hi).2).le)
  have hcard := Finset.card_filter_add_card_filter_not
    (s := Finset.univ) (fun i : Fin I.k => 1 / 4 ≤ r i)
  have hcard' : ((Finset.univ.filter (fun i => 1 / 4 ≤ r i)).card : ℝ) +
      ((Finset.univ.filter (fun i => ¬ 1 / 4 ≤ r i)).card : ℝ) = I.k := by
    rw [← Nat.cast_add, hcard, Finset.card_univ, Fintype.card_fin]
  have htot : (I.k : ℝ) / 2 ≤ ∑ i, r i := h.total
  rw [hD]
  linarith
