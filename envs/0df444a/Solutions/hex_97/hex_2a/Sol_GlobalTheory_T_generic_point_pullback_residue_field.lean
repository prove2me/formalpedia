-- Prove2me | solution 1 for GlobalTheory.T.generic_point_pullback_residue_field
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T05:22:19.222513+00:00
-- url     : https://prove2.me/submissions/de5afe24-3c48-4c22-bee6-0842d48d78fe

import Mathlib
import Definitions.hex_97.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericPointPullbackResidueField
import Mathlib
import Definitions.hex_98.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericPointPullbackResidueFieldStatement
import Theorems.hex_4f.hex_62.Thm_GlobalTheory_FibreFlat_FlatOver_tensor
import Theorems.hex_44.hex_65.Thm_GlobalTheory_IsAmpleLB_tensor
import Theorems.hex_1c.hex_94.Thm_GlobalTheory_IsQuasiRegularSeq_tensor
import Theorems.hex_3e.hex_cd.Thm_GlobalTheory_PullbackGenericTensor_isField_tensor
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : (∀ (R : CommRingCat.{0}) (q : Spec R), (∀ q' : Spec R, q' = q) → IsField ((Spec R).presheaf.stalk q) → IsField R) → ∀ {X Y S : Scheme.{0}} (f : X ⟶ S) (g : Y ⟶ S) [IsIntegral (Limits.pullback f g)], IsPreimmersion (Scheme.Pullback.Triplet.ofPoint (genericPoint (Limits.pullback f g : Scheme.{0}))).SpecTensorTo → g.residueDegree (Limits.pullback.snd f g (genericPoint (Limits.pullback f g : Scheme.{0}))) ≠ 0 → IsField (Scheme.Pullback.Triplet.ofPoint (genericPoint (Limits.pullback f g : Scheme.{0}))).tensor := by
  first | exact @GlobalTheory.PullbackGenericTensor.isField_tensor | exact GlobalTheory.PullbackGenericTensor.isField_tensor | (intros; apply GlobalTheory.PullbackGenericTensor.isField_tensor <;> assumption)
end _root_.GlobalTheory.T
