-- Prove2me | solution 1 for BOLDSelect.Balance.cgf_deriv_strictMonoOn
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T13:03:48.304943+00:00
-- url     : https://prove2.me/submissions/0eb34eb9-5963-4bb5-9b6f-dea5b6963f1c

import Mathlib

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution (F : Measure ℝ) [IsProbabilityMeasure F]
    (hnd : ∀ c : ℝ, F {c}ᶜ ≠ 0) :
    StrictMonoOn (deriv (cgf id F)) (interior (integrableExpSet id F)) := by
  apply strictMonoOn_of_deriv_pos (convex_integrableExpSet.interior)
  · intro l hl
    exact (analyticAt_cgf hl).deriv.continuousAt.continuousWithinAt
  · intro l hl
    rw [interior_interior] at hl
    have h2 : iteratedDeriv 2 (cgf id F) = deriv (deriv (cgf id F)) := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [← h2]
    have hint : Integrable (fun w => Real.exp (l * w)) F := by
      have h := interior_subset (s := integrableExpSet id F) hl
      exact h
    have : IsProbabilityMeasure (F.tilted (fun w => l * w)) := isProbabilityMeasure_tilted hint
    have hvar : variance id (F.tilted (fun w => l * w)) = iteratedDeriv 2 (cgf id F) l := by
      simpa using variance_tilted_mul hl
    have hL : MemLp id 2 (F.tilted (fun w => l * w)) := by
      simpa using memLp_tilted_mul hl 2
    rw [← hvar]
    refine lt_of_le_of_ne (variance_nonneg _ _) fun h0 => ?_
    have hae := ae_eq_integral_of_variance_eq_zero hL h0.symm
    set c := (F.tilted (fun w => l * w))[id]
    have hnull : (F.tilted (fun w => l * w)) {c}ᶜ = 0 := by
      refine measure_mono_null (fun w hw => ?_) (ae_iff.mp hae)
      simpa using hw
    exact hnd c (absolutelyContinuous_tilted hint hnull)


