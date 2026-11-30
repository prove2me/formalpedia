-- Prove2me | solution 1 for SPQPoly.theorem_3_3
-- status  : ACCEPTED   (prove)
-- author  : @Helton
-- created : 2026-11-29T08:54:09.807175+00:00
-- url     : https://prove2.me/submissions/5aa9ad5d-ae61-41d1-b292-71ec6214cd46

import Definitions.hex_90.hex_55.Def_SPQPoly_NSPQ
import Definitions.hex_d9.hex_47.Def_SPQPoly_SigmaSPQ
import Theorems.hex_6c.hex_f1.Thm_SPQPoly_p33_multiplier_sos
import Theorems.hex_97.hex_3a.Thm_SPQPoly_p33_not_sos

open MvPolynomial SPQPoly

private abbrev P := MvPolynomial (Fin 3) ℝ

private theorem spq_p33 : IsSPQ p33 := by
  let u : Polynomial ℝ := Polynomial.X ^ 4 + Polynomial.C 2 * Polynomial.X ^ 2
  let q : P := C (9 / 4 : ℝ) + C (8 : ℝ) * X 0 * X 1 +
    C (8 : ℝ) * X 0 * X 2 + C (8 : ℝ) * X 1 * X 2
  refine ⟨∑ i : Fin 3, Polynomial.aeval (X i : P) u, q, ⟨fun _ => u, rfl⟩, ?_, ?_⟩
  · have cross (i j : Fin 3) : (C (8 : ℝ) * X i * X j : P).totalDegree ≤ 2 := by
      calc
        _ ≤ (C (8 : ℝ) * X i : P).totalDegree + (X j : P).totalDegree := totalDegree_mul _ _
        _ ≤ ((C (8 : ℝ) : P).totalDegree + (X i : P).totalDegree) +
              (X j : P).totalDegree := Nat.add_le_add_right (totalDegree_mul _ _) _
        _ = 2 := by simp
    dsimp only [q]
    iterate 3 refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    all_goals first | exact cross _ _ | simp
  · simp [u, q, p33, Fin.sum_univ_three]
    ring

private theorem degree_p33 : p33.totalDegree = 4 := by
  apply le_antisymm
  · simp only [p33, X_pow_eq_monomial]
    simp only [X, C_apply, monomial_mul]
    repeat' apply (totalDegree_add _ _).trans (max_le ?_ ?_)
    all_goals
      apply (totalDegree_monomial_le _ _).trans
      first
      | solve | simp
      | change Finsupp.degree (_ : Fin 3 →₀ ℕ) ≤ 4
        rw [Finsupp.degree_eq_sum, Fin.sum_univ_three]
        simp (config := { decide := true })
  · have hc : coeff (Finsupp.single 0 4) p33 = 1 := by
      simp only [p33, X_pow_eq_monomial]
      simp only [X, C_apply, monomial_mul, coeff_add, coeff_monomial, zero_add]
      simp (config := { decide := true }) [Finsupp.ext_iff, Fin.forall_fin_succ]
    have hm : Finsupp.single 0 4 ∈ p33.support := mem_support_iff.mpr (by rw [hc]; norm_num)
    simpa using le_totalDegree hm

private theorem eval_sos_nonneg (x : Fin 3 → ℝ) {s : P} (h : IsSumSq s) : 0 ≤ eval x s := by
  induction h with
  | zero => simp
  | sq_add a _ ih =>
    rw [map_add, map_mul]
    exact add_nonneg (mul_self_nonneg _) ih

private theorem nonnegative_p33 (x : Fin 3 → ℝ) : 0 ≤ eval x p33 := by
  have hm := eval_sos_nonneg x p33_multiplier_sos
  simp only [map_mul, map_add, map_pow, eval_X] at hm
  rcases (show 0 ≤ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 by positivity).eq_or_lt with hz | hpos
  · obtain ⟨h01, h2⟩ := (add_eq_zero_iff_of_nonneg
        (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)).mp hz.symm
    obtain ⟨h0, h1⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp h01
    norm_num [p33, sq_eq_zero_iff.mp h0, sq_eq_zero_iff.mp h1, sq_eq_zero_iff.mp h2]
  · exact (mul_nonneg_iff_of_pos_left hpos).mp hm

theorem solution : p33 ∈ NSPQ 3 4 \ SigmaSPQ 3 4 := by
  exact ⟨⟨spq_p33, degree_p33, nonnegative_p33⟩, fun h => p33_not_sos h.2.2⟩
