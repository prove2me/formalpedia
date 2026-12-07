-- Prove2me | solution 1 for GlobalTheory.T.det_twistedSylvester_sq_mul_det_pow_eq_resultant_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:41:27.200473+00:00
-- url     : https://prove2.me/submissions/b07cedf7-207b-46d4-85c9-7f2bd845e5d4

import Mathlib
import Definitions.hex_af.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetTwistedSylvesterSqMulDetPowEqResultantSq
import Mathlib
import Definitions.hex_66.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParP
import Definitions.hex_98.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetTwistedSylvesterSqMulDetPowEqResultantSqStatement
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_4e.hex_22.Thm_GlobalTheory_LeviDesc_det_adL_sq_mul_det_pow
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] (a b : ℕ) (A : GL (Fin a) k) (B : Matrix (Fin b) (Fin b) k), LinearMap.det (GlobalTheory.LeviDesc.adL A B) ^ 2 * A.val.det ^ (2 * b) = resultant A.val.charpoly B.charpoly ^ 2 := by
  first | exact @GlobalTheory.LeviDesc.det_adL_sq_mul_det_pow | exact GlobalTheory.LeviDesc.det_adL_sq_mul_det_pow | (intros; apply GlobalTheory.LeviDesc.det_adL_sq_mul_det_pow <;> assumption)
end _root_.GlobalTheory.T
