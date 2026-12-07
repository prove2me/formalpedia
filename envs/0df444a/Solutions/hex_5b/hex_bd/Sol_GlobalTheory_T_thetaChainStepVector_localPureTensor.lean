-- Prove2me | solution 1 for GlobalTheory.T.thetaChainStepVector_localPureTensor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:48:12.746299+00:00
-- url     : https://prove2.me/submissions/bc32527d-eac9-4a90-8e6e-9f4db9a2c2ea

import Mathlib
import Definitions.hex_ae.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaChainStepVectorLocalPureTensor
import Definitions.hex_a2.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrictedTensorBasePointNormSq
import Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntOv
import Definitions.hex_65.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaChainStepVectorLocalPureTensorStatement
import Theorems.hex_01.hex_d1.Thm_GlobalTheory_StepVec_stepVecLocal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting GlobalTheory.PlaceTensor
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ D : D7, StepVecLocal D := by
  first | exact @GlobalTheory.StepVec.stepVecLocal | exact GlobalTheory.StepVec.stepVecLocal | (intros; apply GlobalTheory.StepVec.stepVecLocal <;> assumption)
end _root_.GlobalTheory.T
