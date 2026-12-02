-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.rsm_tail
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T01:52:50.061097+00:00
-- url     : https://prove2.me/submissions/726dc8cc-9cde-4eff-952c-49cab7e852f0

import Definitions.hex_05.hex_23.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_RSubMean
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open MeasureTheory Set in
theorem aux_gam (k : ℕ) :
    IntegrableOn (fun y : ℝ => y ^ k * Real.exp (-y ^ 2)) (Ioi 0) ∧
    ∫ y in Ioi (0:ℝ), y ^ k * Real.exp (-y ^ 2) = (1/2) * Real.Gamma (((k:ℝ)+1)/2) := by
  have hk : (-1:ℝ) < (k:ℝ) := by
    have : (0:ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  have h1 := integral_rpow_mul_exp_neg_rpow (p := 2) (q := (k:ℝ)) two_pos hk
  have h2 := integrableOn_rpow_mul_exp_neg_rpow (p := 2) (s := (k:ℝ)) hk two_pos
  simp only [Real.rpow_natCast, Real.rpow_two] at h1 h2
  exact ⟨h2, by rw [h1]⟩
end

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
theorem _root_.solution (N : ℕ) (hN : 1 ≤ N) :
    ∫ y in Ioi (0 : ℝ), y ^ (2 * N - 1) *
        (Set.indicator (Ioi (Real.sqrt (2 * N))) (fun y => Real.exp (-y ^ 2)) y)
      ≤ (1 / 2) * ∫ y in Ioi (0 : ℝ), y ^ (2 * N - 1) * Real.exp (-y ^ 2)  := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have h2N : 2 * N - 1 + 2 = 2 * N + 1 := by omega
  obtain ⟨hi1, hA⟩ := aux_gam (2 * N - 1)
  obtain ⟨hi3, hB⟩ := aux_gam (2 * N + 1)
  have hc1 : (((2 * N - 1 : ℕ) : ℝ) + 1) / 2 = N := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hc3 : (((2 * N + 1 : ℕ) : ℝ) + 1) / 2 = (N : ℝ) + 1 := by
    push_cast; ring
  rw [hc1] at hA
  rw [hc3, Real.Gamma_add_one hN'.ne'] at hB
  have hBA : ∫ y in Ioi (0:ℝ), y ^ (2 * N + 1) * Real.exp (-y ^ 2) =
      N * ∫ y in Ioi (0:ℝ), y ^ (2 * N - 1) * Real.exp (-y ^ 2) := by
    rw [hA, hB]; ring
  have hgi : IntegrableOn (fun y : ℝ => y ^ (2 * N + 1) * Real.exp (-y ^ 2) / (2 * N)) (Ioi 0) :=
    hi3.div_const _
  have hle : ∫ y in Ioi (0 : ℝ), y ^ (2 * N - 1) *
        (Set.indicator (Ioi (Real.sqrt (2 * N))) (fun y => Real.exp (-y ^ 2)) y) ≤
      ∫ y in Ioi (0:ℝ), y ^ (2 * N + 1) * Real.exp (-y ^ 2) / (2 * N) := by
    refine integral_mono_of_nonneg ?_ hgi ?_
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall (fun y hy => ?_))
      have hy0 : 0 < y := hy
      simp only [Pi.zero_apply]
      by_cases hm : y ∈ Ioi (Real.sqrt (2 * N))
      · rw [Set.indicator_of_mem hm]; positivity
      · rw [Set.indicator_of_notMem hm]; simp
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall (fun y hy => ?_))
      have hy0 : 0 < y := hy
      dsimp only
      by_cases hm : y ∈ Ioi (Real.sqrt (2 * N))
      · rw [Set.indicator_of_mem hm]
        have hy2 : 2 * (N:ℝ) ≤ y ^ 2 := by
          have h1 : Real.sqrt (2 * N) < y := hm
          have h2 : (Real.sqrt (2 * N)) ^ 2 = 2 * N := Real.sq_sqrt (by positivity)
          nlinarith [Real.sqrt_nonneg (2 * (N:ℝ))]
        have hpow : y ^ (2 * N + 1) = y ^ (2 * N - 1) * y ^ 2 := by
          rw [← pow_add, h2N]
        rw [hpow, le_div_iff₀ (by positivity)]
        have hE : 0 < Real.exp (-y ^ 2) := Real.exp_pos _
        have hp : 0 < y ^ (2 * N - 1) := by positivity
        nlinarith [mul_pos hp hE]
      · rw [Set.indicator_of_notMem hm]
        simp only [mul_zero]
        positivity
  have hint : ∫ y in Ioi (0:ℝ), y ^ (2 * N + 1) * Real.exp (-y ^ 2) / (2 * N) =
      (1 / 2) * ∫ y in Ioi (0:ℝ), y ^ (2 * N - 1) * Real.exp (-y ^ 2) := by
    rw [integral_div, hBA]
    field_simp
  linarith

