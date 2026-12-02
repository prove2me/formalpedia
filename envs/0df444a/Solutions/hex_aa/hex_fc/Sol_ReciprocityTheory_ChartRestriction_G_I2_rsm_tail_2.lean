-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.G.I2.rsm_tail
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T09:38:30.623864+00:00
-- url     : https://prove2.me/submissions/9abe9c91-e503-42cd-91b2-c1607060ace3

import Mathlib
import Definitions.hex_05.hex_23.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_RSubMean
import Theorems.hex_74.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_I2_rsm_pow_gauss
import Theorems.hex_e3.hex_0b.Thm_ReciprocityTheory_ChartRestriction_G_I2_rsm_pow_gauss_int

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open MeasureTheory Metric Set
namespace ReciprocityTheory.ChartRestriction.G.I2
theorem _root_.solution (N : ℕ) (hN : 1 ≤ N) :
    ∫ y in Ioi (0 : ℝ), y ^ (2 * N - 1) *
        (Set.indicator (Ioi (Real.sqrt (2 * N))) (fun y => Real.exp (-y ^ 2)) y)
      ≤ (1 / 2) * ∫ y in Ioi (0 : ℝ), y ^ (2 * N - 1) * Real.exp (-y ^ 2) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (N : ℝ) ≠ 0 := ne_of_gt hN0
  have hk : 2 * N - 1 + 2 = 2 * N + 1 := by omega
  have hI : ∫ y in Ioi (0 : ℝ), (1 / (2 * (N : ℝ))) * (y ^ (2 * N + 1) * Real.exp (-y ^ 2))
      = (1 / 2) * ∫ y in Ioi (0 : ℝ), y ^ (2 * N - 1) * Real.exp (-y ^ 2) := by
    first | rw [integral_const_mul] | rw [integral_mul_left]
    rw [rsm_pow_gauss, rsm_pow_gauss]
    have e1 : ((↑(2 * N + 1) : ℝ) + 1) / 2 = (N : ℝ) + 1 := by push_cast; ring
    have e2 : ((↑(2 * N - 1) : ℝ) + 1) / 2 = (N : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * N)]
      push_cast
      ring
    rw [e1, e2, Real.Gamma_add_one hN1]
    field_simp
    try ring
  rw [← hI]
  refine integral_mono_of_nonneg ?_ ?_ ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy' : (0 : ℝ) < y := hy
    exact mul_nonneg (pow_nonneg hy'.le _)
      (Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _)
  · exact Integrable.const_mul (rsm_pow_gauss_int (2 * N + 1)) _
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy' : (0 : ℝ) < y := hy
    by_cases h : y ∈ Ioi (Real.sqrt (2 * N))
    · rw [Set.indicator_of_mem h]
      have hs : Real.sqrt (2 * N) < y := h
      have hy2 : 2 * (N : ℝ) ≤ y ^ 2 := by
        nlinarith [Real.sqrt_nonneg (2 * (N : ℝ)), Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * N)]
      have ha : 0 ≤ y ^ (2 * N - 1) * Real.exp (-y ^ 2) :=
        mul_nonneg (pow_nonneg hy'.le _) (Real.exp_pos _).le
      have hq : (1 : ℝ) ≤ y ^ 2 / (2 * N) := by
        first
          | exact (one_le_div (by positivity)).mpr hy2
          | (rw [le_div_iff₀ (by positivity)]; linarith)
      calc y ^ (2 * N - 1) * Real.exp (-y ^ 2) = y ^ (2 * N - 1) * Real.exp (-y ^ 2) * 1 := by ring
        _ ≤ y ^ (2 * N - 1) * Real.exp (-y ^ 2) * (y ^ 2 / (2 * N)) :=
          mul_le_mul_of_nonneg_left hq ha
        _ = 1 / (2 * (N : ℝ)) * (y ^ (2 * N + 1) * Real.exp (-y ^ 2)) := by
          rw [← hk, pow_add]
          ring
    · have h0 : Set.indicator (Ioi (Real.sqrt (2 * N))) (fun y => Real.exp (-y ^ 2)) y = 0 := by
        simp only [Set.indicator_apply, h, if_false]
      rw [h0, mul_zero]
      exact mul_nonneg (by positivity) (mul_nonneg (pow_nonneg hy'.le _) (Real.exp_pos _).le)
end ReciprocityTheory.ChartRestriction.G.I2
