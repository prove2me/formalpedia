-- Prove2me | solution 1 for Kyprianou.Ch05.passageJumpIntegralCentreV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:35:25.924256+00:00
-- url     : https://prove2.me/submissions/662993c0-75a6-4438-ac08-671c8004a838

import Theorems.hex_52.hex_de.Thm_Kyprianou_Ch05_boundedJumpKernelIntegrableV1
import Mathlib
import Definitions.hex_63.hex_3c.Def_Kyprianou_Ch05_WeakPassageObservables
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch05
open scoped NNReal ENNReal
set_option autoImplicit false
/-- Linearity of the finite first moment jump kernel. -/
theorem solution
    (Pi : Measure Real) [SigmaFinite Pi]
    (hTI : IntegrableOn (fun y : Real => (Pi (Ioi y)).toReal) (Ici 0) volume)
    (hfin : ∀ᵐ y ∂volume.restrict (Ici (0 : Real)), Pi (Ioi y) < ⊤)
    (f : Real × Real → Real) (hf : IsBoundedContinuousTest f) (c : Real) :
    (∫ y in Ici (0 : Real), ∫ z in Ioi y, (f (z-y,y)-c) ∂Pi ∂volume) =
      (∫ y in Ici (0 : Real), ∫ z in Ioi y, f (z-y,y) ∂Pi ∂volume) -
      c * (∫ y in Ici (0 : Real), ∫ z in Ioi y, (1 : Real) ∂Pi ∂volume) := by
  obtain ⟨M,hM,hb⟩ := hf.2
  have hF := boundedJumpKernelIntegrableV1 Pi f hf.1 M hb hTI hfin
  have hC : IntegrableOn (fun y : Real => c * (Pi (Ioi y)).toReal) (Ici 0) volume :=
    hTI.const_mul c
  have he : (fun y : Real => ∫ z in Ioi y, (f (z-y,y)-c) ∂Pi) =ᵐ[volume.restrict (Ici 0)]
      (fun y => (∫ z in Ioi y, f (z-y,y) ∂Pi) - c * (Pi (Ioi y)).toReal) := by
    filter_upwards [hfin] with y hy
    letI : IsFiniteMeasure (Pi.restrict (Ioi y)) :=
      ⟨by simpa [Measure.restrict_apply_univ] using hy⟩
    have hc : Continuous (fun z : Real => f (z-y,y)) :=
      hf.1.comp ((continuous_id.sub continuous_const).prodMk continuous_const)
    have hi : Integrable (fun z : Real => f (z-y,y)) (Pi.restrict (Ioi y)) :=
      (integrable_const M).mono' hc.aestronglyMeasurable
        (Eventually.of_forall fun z => by simpa [Real.norm_eq_abs] using hb (z-y,y))
    rw [integral_sub hi (integrable_const c)]
    simp [integral_const, measureReal_def, Measure.restrict_apply_univ, mul_comm]
  rw [integral_congr_ae he, integral_sub hF hC, integral_const_mul]
  congr 1
  congr 1
  apply integral_congr_ae
  filter_upwards with y
  simp [integral_const, measureReal_def, Measure.restrict_apply_univ]
