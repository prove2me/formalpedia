-- Prove2me | solution 1 for GlobalTheory.LocRatPt.norm_eq_one_of_root
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:27:00.796822+00:00
-- url     : https://prove2.me/submissions/ce3ab923-64dd-4570-83fd-3b43b997f358

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_91.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceConjugationPropertiesCmField
import Definitions.hex_aa.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalTwistContinuousInvolutionIntegralPropertiesStatement
import Definitions.hex_87.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormRootOfUnitary
import Definitions.hex_85.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalPointsIntegralAlmostAll
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_5a.hex_a8.Thm_GlobalTheory_UnitaryCharpolyRootNorm_norm_root_charpoly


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
noncomputable section
open GlobalTheory GlobalTheory.LocRatPt
open scoped ComplexOrder
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
namespace GlobalTheory.LocRatPt
theorem _root_.solution (γ : UE E n) (τ : E →+* ℂ) (z : ℂ)
    (hz : z ∈ ((γ.1 : GL (Fin n) E).val.charpoly.map τ).roots) : ‖z‖ = 1 := by
  first
  | (rename_i h_1 h_2 h_3; revert E h_1 h_2 h_3 n γ τ z hz; exact @_root_.GlobalTheory.UnitaryCharpolyRootNorm.norm_root_charpoly)
  | exact @_root_.GlobalTheory.UnitaryCharpolyRootNorm.norm_root_charpoly
  | exact _root_.GlobalTheory.UnitaryCharpolyRootNorm.norm_root_charpoly
  | (apply _root_.GlobalTheory.UnitaryCharpolyRootNorm.norm_root_charpoly <;> assumption)
  | (intros; apply _root_.GlobalTheory.UnitaryCharpolyRootNorm.norm_root_charpoly <;> assumption)
  | (intros; apply @_root_.GlobalTheory.UnitaryCharpolyRootNorm.norm_root_charpoly <;> first | assumption | infer_instance)
  | (intros; exact _root_.GlobalTheory.UnitaryCharpolyRootNorm.norm_root_charpoly ..)
end GlobalTheory.LocRatPt
