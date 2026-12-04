-- Prove2me | solution 1 for GlobalTheory.T.joint_shape_forced_lambda
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T18:43:25.964839+00:00
-- url     : https://prove2.me/submissions/75bbb09a-ed32-4c79-84a0-287370ce322f

import Mathlib
import Definitions.hex_0a.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JointShapeForcedLambda
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_83.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JointShapeForcedLambdaStatement
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_60.hex_f2.Thm_GlobalTheory_RealLift_jointShape_halfKappa


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (P Q P' Q' R S : ℕ) (κ : ℤ), GlobalTheory.RealLift.Num P Q P' Q' R S κ → (∀ μ' : Formalism.BasicNotions.TH.Ix R S → ℚ, Formalism.BasicNotions.TH.JointShape P Q R S (fun _ => (κ : ℚ) / 2) μ' → μ' = GlobalTheory.RealLift.lam P Q R S κ) ∧ ∀ μ' : Formalism.BasicNotions.TH.Ix R S → ℚ, Formalism.BasicNotions.TH.JointShape P' Q' R S (fun _ => -((κ : ℚ) / 2)) μ' → (fun c => μ' c + (κ : ℚ) / 2) = GlobalTheory.RealLift.lam P Q R S κ := by
  first | exact @GlobalTheory.RealLift.jointShape_halfKappa | exact GlobalTheory.RealLift.jointShape_halfKappa | (intros; apply GlobalTheory.RealLift.jointShape_halfKappa <;> assumption)
end _root_.GlobalTheory.T
