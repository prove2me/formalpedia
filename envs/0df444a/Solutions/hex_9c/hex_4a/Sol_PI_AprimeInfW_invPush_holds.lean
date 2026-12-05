-- Prove2me | solution 1 for PI.AprimeInfW.invPush_holds
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:46:36.498237+00:00
-- url     : https://prove2.me/submissions/5ea20e60-077a-4bcc-bc2b-bb4e90ac44dc

import Mathlib
import Definitions.hex_7e.hex_21.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PushCut
import Definitions.hex_9a.hex_8e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_SplitG
import Definitions.hex_de.hex_50.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PushInv
import Theorems.hex_92.hex_3a.Thm_PI_AprimeInfW_measurable_mul_leftHA
import Theorems.hex_56.hex_84.Thm_PI_AprimeInfW_measurable_orbM
import Theorems.hex_4e.hex_9d.Thm_PI_AprimeInfW_measurable_smul_tupI
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.AprimeInfW
open MeasureTheory NumberField Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub
  Formalism.L2.SG.TypedSets Formalism.L2.SG.Pf.NcReal
open scoped TensorProduct
theorem solution : InvPush := by
  intro D X u' ψ hT μinf νinf fibInf _ g
  have : X.measG.μGinf.IsHaarMeasure := X.measG_norm.2.1
  rw [Measure.map_map (measurable_smul_tupI X g) (measurable_orbM X u')]
  have e : (fun y : TupI X => g • y) ∘ orbM X u' = orbM X u' ∘ (fun h => g * h) := by
    funext h
    simp only [Function.comp, orbM, mul_smul]
  rw [e, ← Measure.map_map (measurable_orbM X u') (measurable_mul_leftHA X g),
    map_mul_left_eq_self]
