-- Prove2me | solution 1 for Kyprianou.Ch05.passageTriangleConstantMomentV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:17:07.613279+00:00
-- url     : https://prove2.me/submissions/48d0b085-3d95-4136-8405-8a2f6c7419ad

import Theorems.hex_ff.hex_7a.Thm_Kyprianou_Ch05_uniformSplitTriangleFubiniV1
import Mathlib
import Definitions.hex_63.hex_3c.Def_Kyprianou_Ch05_WeakPassageObservables
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch05
open scoped NNReal ENNReal Topology
set_option autoImplicit false
/-- Constant test jump integral equals the positive first moment. -/
theorem solution
    (Pi : Measure Real) [SigmaFinite Pi]
    (hMoment : (∫⁻ v in Ioi (0 : Real), ENNReal.ofReal v ∂Pi) < ⊤) :
    (∫ y in Ici (0 : Real), ∫ z in Ioi y, (1 : Real) ∂Pi ∂volume) =
      (∫⁻ v in Ioi (0 : Real), ENNReal.ofReal v ∂Pi).toReal := by
  have hf : IsBoundedContinuousTest (fun _ : Real × Real => (1 : Real)) :=
    ⟨continuous_const, 1, by norm_num, fun _ => by norm_num⟩
  have he := uniformSplitTriangleFubiniV1 Pi hMoment _ hf
  simp only at he
  rw [he]
  have hinner (v : Real) : (∫ y in Ico (0 : Real) v, (1 : Real) ∂volume) =
      (ENNReal.ofReal v).toReal := by
    simp [integral_const, measureReal_def, Measure.restrict_apply_univ, Real.volume_Ico]
  simp_rw [hinner]
  rw [integral_toReal ENNReal.measurable_ofReal.aemeasurable
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  congr 1
  rw [← lintegral_indicator measurableSet_Ioi]
  apply lintegral_congr
  intro v
  by_cases hv : 0 < v
  · simp [hv]
  · simp [hv, ENNReal.ofReal_eq_zero.mpr (le_of_not_gt hv)]
