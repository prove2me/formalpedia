-- Prove2me | solution 1 for Kyprianou.Ch05.creepingZeroDriftPointwiseV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T22:21:43.080088+00:00
-- url     : https://prove2.me/submissions/16146076-2678-4c9a-b04e-14036dd881fc

import Mathlib
import Theorems.hex_eb.hex_03.Thm_Kyprianou_Ch05_creepingDensityFromMeasureIdentityV1
open MeasureTheory Set Kyprianou.Ch05
open scoped ENNReal
set_option autoImplicit false
/-- Zero-drift pointwise exclusion conditional on the positive-creeping regularity theorem. -/
theorem solution
    (p : ℝ → ℝ) (V : Measure ℝ) (hV : V ≠ 0)
    (hNonneg : ∀ x : ℝ, 0 < x → 0 ≤ p x)
    (hMeas : Measurable (fun x : ℝ => if 0 < x then p x else 0))
    (hProp : (∃ x : ℝ, 0 < x ∧ 0 < p x) →
      ContinuousOn p (Ioi 0) ∧ ∀ x : ℝ, 0 < x → 0 < p x)
    (hId : ((volume : Measure ℝ).restrict (Ioi 0)).withDensity
      (fun x => ENNReal.ofReal (p x)) = 0) :
    ∀ x : ℝ, 0 < x → p x = 0 := by
  have hDensity : ((volume : Measure ℝ).restrict (Ioi 0)).withDensity
      (fun x => ENNReal.ofReal (p x)) = ENNReal.ofReal (0 : ℝ) • V := by
    simpa using hId
  exact (creepingDensityFromMeasureIdentityV1
    p V 0 hV hNonneg hMeas hProp hDensity).1 rfl
