-- Prove2me | solution 1 for QMultiMean.display_2
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T13:13:44.552491+00:00
-- url     : https://prove2.me/submissions/330986dc-2246-4eea-9edf-e5ae7922f227

import Mathlib
import Definitions.hex_52.hex_3c.Def_QMultiMean_FiniteRandomVariable
import Definitions.hex_ea.hex_cc.Def_QMultiMean_quantile

set_option autoImplicit false

open QMultiMean

theorem solution (d N : ℕ) (P : Fin (N + 1) → ℝ) (Y : Fin (N + 1) → Vec d) (hP : IsPMF P)
    (c : ℝ) (hc0 : 0 < c) (hc1 : c < 1) (j : ℕ) (a : ℝ)
    (hlo : quantile P (fun ω => ‖Y ω‖) (1 / 2 ^ j) ≤ a)
    (hhi : a ≤ quantile P (fun ω => ‖Y ω‖) (c * (1 / 2 ^ j))) :
    a ≤ c ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ ((j : ℝ) / 2) *
      Real.sqrt (expect P (fun ω => ‖Y ω‖ ^ 2)) := by
  have hp : c * (1 / 2 ^ j) ≤ 1 := by
    rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity), one_mul]
    exact hc1.le.trans (one_le_pow₀ (by norm_num))
  refine hhi.trans ?_
  unfold quantile
  apply csSup_le
  · refine ⟨0, ?_⟩
    change c * (1 / 2 ^ j) ≤ prob P (fun ω => 0 ≤ ‖Y ω‖)
    simpa [prob, norm_nonneg, hP.2] using hp
  · intro x hx
    change c * (1 / 2 ^ j) ≤ prob P (fun ω => x ≤ ‖Y ω‖) at hx
    rcases le_total x 0 with hx0 | hx0
    · exact hx0.trans (by positivity)
    have hmoment : c * (1 / 2 ^ j) * x ^ 2 ≤ expect P (fun ω => ‖Y ω‖ ^ 2) := by
      refine (mul_le_mul_of_nonneg_right hx (sq_nonneg x)).trans ?_
      unfold prob expect
      rw [Finset.sum_mul]
      calc
        _ ≤ ∑ ω ∈ Finset.univ.filter (fun ω => x ≤ ‖Y ω‖), P ω * ‖Y ω‖ ^ 2 := by
          refine Finset.sum_le_sum fun ω hω => mul_le_mul_of_nonneg_left ?_ (hP.1 ω)
          exact pow_le_pow_left₀ hx0 (Finset.mem_filter.mp hω).2 2
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun ω _ _ => mul_nonneg (hP.1 ω) (sq_nonneg _))
    calc
      x ≤ Real.sqrt (c⁻¹ * 2 ^ j * expect P (fun ω => ‖Y ω‖ ^ 2)) := by
        apply Real.le_sqrt_of_sq_le
        calc
          x ^ 2 = c⁻¹ * 2 ^ j * (c * (1 / 2 ^ j) * x ^ 2) := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left hmoment (by positivity)
      _ = _ := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_inv,
          Real.rpow_neg hc0.le, ← Real.sqrt_eq_rpow,
          show (j : ℝ) / 2 = (j : ℝ) * (1 / 2) by ring,
          Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.sqrt_eq_rpow]
