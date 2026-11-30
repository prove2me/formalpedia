-- Prove2me | solution 1 for Kyprianou.Ch05.boundedJumpKernelDifferenceV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T11:36:34.578005+00:00
-- url     : https://prove2.me/submissions/3b5641b1-c9a4-458e-9e1c-6cb38a885b7e

import Mathlib
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology Classical
set_option autoImplicit false
theorem solution
    (Pi : Measure Real) (y : Real) (hfin : Pi (Ioi y) ≠ ⊤)
    (f g : Real × Real → Real) (hf : Continuous f) (hg : Continuous g)
    (M N η : Real) (hM : ∀ z : Real × Real, |f z| ≤ M)
    (hN : ∀ z : Real × Real, |g z| ≤ N)
    (hclose : ∀ z : Real × Real, |f z - g z| ≤ η) :
    ‖(∫ z in Ioi y, f (z-y,y) ∂Pi) -
      (∫ z in Ioi y, g (z-y,y) ∂Pi)‖ ≤ η * (Pi (Ioi y)).toReal := by
  letI : IsFiniteMeasure (Pi.restrict (Ioi y)) := isFiniteMeasure_restrict.mpr hfin
  have hfi : Integrable (fun z => f (z-y,y)) (Pi.restrict (Ioi y)) := by
    apply (integrable_const M).mono'
    · exact (show Continuous (fun z : Real => f (z-y,y)) by fun_prop).aestronglyMeasurable
    · exact Eventually.of_forall fun z => by simpa [Real.norm_eq_abs] using hM (z-y,y)
  have hgi : Integrable (fun z => g (z-y,y)) (Pi.restrict (Ioi y)) := by
    apply (integrable_const N).mono'
    · exact (show Continuous (fun z : Real => g (z-y,y)) by fun_prop).aestronglyMeasurable
    · exact Eventually.of_forall fun z => by simpa [Real.norm_eq_abs] using hN (z-y,y)
  rw [← integral_sub hfi hgi]
  have hb := norm_integral_le_of_norm_le_const
    (μ := Pi.restrict (Ioi y)) (f := fun z => f (z-y,y) - g (z-y,y))
    (Eventually.of_forall fun z => by simpa [Real.norm_eq_abs] using hclose (z-y,y))
  simpa [measureReal_def,Measure.restrict_apply_univ] using hb
