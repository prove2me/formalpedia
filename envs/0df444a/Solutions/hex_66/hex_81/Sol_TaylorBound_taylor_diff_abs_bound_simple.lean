-- Prove2me | solution 1 for TaylorBound.taylor_diff_abs_bound_simple
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:22:30.791698+00:00
-- url     : https://prove2.me/submissions/e983b445-4931-4261-b58c-23ab1beeec68

import Definitions.hex_99.hex_42.Def_SLT_GaussianPoincare_EfronSteinApp
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Definitions.hex_91.hex_39.Def_SLT_GaussianPoincare_TaylorBound
import Theorems.hex_f0.hex_b8.Thm_TaylorBound_aPlusProd_sub_aMinusProd
import Theorems.hex_8b.hex_8e.Thm_TaylorBound_firstDerivBound_nonneg
import Theorems.hex_b3.hex_ed.Thm_TaylorBound_firstDerivBound_spec
import Theorems.hex_b8.hex_92.Thm_TaylorBound_differentiable_of_contDiff2
import Theorems.hex_9d.hex_4f.Thm_EfronSteinApp_CompactlySupportedSmooth_continuous


set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter Set Function
open scoped ENNReal Topology
open TaylorBound
open EfronSteinApp RademacherApprox
variable (n : ℕ) [NeZero n]
namespace TaylorBound
theorem _root_.solution {f : ℝ → ℝ} (hf : CompactlySupportedSmooth f)
    (x : RademacherSpace n) :
    |f (aPlusProd n 0 x) - f (aMinusProd n 0 x)| ≤
    2 * firstDerivBound f hf / Real.sqrt n := by
  let aplus := aPlusProd n 0 x
  let aminus := aMinusProd n 0 x
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hdiff : aplus - aminus = 2 / Real.sqrt n := aPlusProd_sub_aMinusProd n x
  have hdiff_f := differentiable_of_contDiff2 hf.1

  by_cases heq : aplus = aminus
  · -- aplus = aminus case (edge case)
    simp only [aplus, aminus] at heq
    rw [heq, sub_self, abs_zero]
    apply div_nonneg
    apply mul_nonneg (by norm_num) (firstDerivBound_nonneg hf)
    exact le_of_lt hsqrt_pos
  · -- General case: use MVT
    have hlt_correct : aminus < aplus := by
      have h2pos : (0 : ℝ) < 2 / Real.sqrt n := div_pos (by norm_num) hsqrt_pos
      linarith [hdiff.symm ▸ h2pos]
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_deriv_eq_slope f hlt_correct
      hdiff_f.continuous.continuousOn (hdiff_f.differentiableOn.mono Ioo_subset_Icc_self)
    have heq_diff : f aplus - f aminus = deriv f ξ * (aplus - aminus) := by
      have h := hξ_eq
      have hne : aplus - aminus ≠ 0 := sub_ne_zero.mpr heq
      field_simp at h ⊢
      linarith

    calc |f aplus - f aminus|
        = |deriv f ξ * (aplus - aminus)| := by rw [heq_diff]
      _ = |deriv f ξ| * |aplus - aminus| := abs_mul _ _
      _ = |deriv f ξ| * (2 / Real.sqrt n) := by
          rw [hdiff, abs_of_pos (div_pos (by norm_num) hsqrt_pos)]
      _ ≤ firstDerivBound f hf * (2 / Real.sqrt n) := by
          apply mul_le_mul_of_nonneg_right (firstDerivBound_spec hf ξ)
          apply div_nonneg (by norm_num) (le_of_lt hsqrt_pos)
      _ = 2 * firstDerivBound f hf / Real.sqrt n := by ring
end TaylorBound
