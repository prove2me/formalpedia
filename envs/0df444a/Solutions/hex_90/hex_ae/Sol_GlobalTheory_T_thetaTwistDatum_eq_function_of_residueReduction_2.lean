-- Prove2me | solution 2 for GlobalTheory.T.thetaTwistDatum_eq_function_of_residueReduction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:16:06.705588+00:00
-- url     : https://prove2.me/submissions/7c1cda18-3c0d-4135-9fe2-b6198d344f1a

import Mathlib
import Definitions.hex_38.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaTwistDatumEqFunctionOfResidueReduction
import Definitions.hex_38.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsRedMap
import Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntOv
import Definitions.hex_cd.hex_32.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaTwistDatumEqFunctionOfResidueReductionStatement
import Theorems.hex_00.hex_58.Thm_GlobalTheory_StepVec_phiQ_eq_viaRed_qLoc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting GlobalTheory.PlaceTensor GlobalTheory.StepVec
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (v : FinPl D) (φ : SplitProj D v) (PP : Formalism.L2.DIV.Pl D.host.E)
    (r : v.adicCompletionIntegers D.host.F →+* Formalism.L2.DIV.kP PP), IsRedMap φ PP r →
    ∀ (a b k : ℕ) (mu : (Fv D.host.F v)ˣ →* ℂˣ) (ξ : (Formalism.L2.DIV.kP PP)ˣ →* ℂˣ), LiftsChar φ PP mu ξ⁻¹ →
    ∀ Y : Matrix (Fin b) (Fin a) (Fv D.host.F v), phiQ v k mu Y = viaRed r (qLoc k PP ξ) Y := by
  first | exact @GlobalTheory.StepVec.phiQ_eq_viaRed_qLoc | exact GlobalTheory.StepVec.phiQ_eq_viaRed_qLoc | (intros; apply GlobalTheory.StepVec.phiQ_eq_viaRed_qLoc <;> assumption)
end _root_.GlobalTheory.T
