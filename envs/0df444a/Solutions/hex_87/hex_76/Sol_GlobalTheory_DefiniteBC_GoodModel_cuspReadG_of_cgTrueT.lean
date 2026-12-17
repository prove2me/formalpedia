-- Prove2me | solution 1 for GlobalTheory.DefiniteBC.GoodModel.cuspReadG_of_cgTrueT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:01:51.613448+00:00
-- url     : https://prove2.me/submissions/ea445b85-4f0e-4964-94d3-d29d6c93b1ba

import Mathlib
import Definitions.hex_f2.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DivisibleGroupTowerCompatibility
import Definitions.hex_d9.hex_c0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CGTrueT
import Definitions.hex_4a.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CuspReadTOfCuspRead
import Definitions.hex_83.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClsLocEqOfIsLocComp
import Definitions.hex_83.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicFormsFiniteGL
import Definitions.hex_18.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLocCompAndIsLocLoc
import Definitions.hex_cd.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__NotIsComplementaryProductAbsPow_fc185338c5a132da
import Definitions.hex_31.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CuspReadGIffCuspReadT
import Theorems.hex_c6.hex_db.Thm_GlobalTheory_DefiniteBC_GoodModel_cuspReadG_iff_cuspReadT
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_a9.hex_b5.Thm_GlobalTheory_AutomorphicL2Unitary_IsSubrep_inf
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_43.hex_79.Thm_GlobalTheory_CuspRep_ParLawsT_isRecT_locRecT
import Theorems.hex_49.hex_5d.Thm_GlobalTheory_Grow_IsQuotIntL1_zero
import Theorems.hex_72.hex_cc.Thm_GlobalTheory_Grow_RapidDec_zero
import Theorems.hex_10.hex_27.Thm_GlobalTheory_IsSaturatedSubmodule_inf
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_05.hex_85.Thm_GlobalTheory_OneRep_Repr_zero
import Theorems.hex_4c.hex_4b.Thm_GlobalTheory_RecT_cuspReadT_recMapT
import Theorems.hex_a1.hex_c9.Thm_GlobalTheory_RecT_isRecT_iff
import Theorems.hex_9d.hex_1a.Thm_GlobalTheory_UAut_IsCentral_zero
import Theorems.hex_20.hex_b9.Thm_GroundTheory_Automorphic_UnitaryRep_IsInvariant_inf
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands
open GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.DefiniteBC GlobalTheory.RowTie
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.DefiniteBC GlobalTheory.DefiniteBC.GoodModel
attribute [local instance] host_isCMField
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} {N : NData R H what₂} {A : NAut N}
namespace GlobalTheory.DefiniteBC.GoodModel
theorem _root_.solution (hT : UpperTheory.Zero.LLC.RecTExists) (D : D7) (T : WDTie D.nd D.naut)
    (C : GlobalTheory.HeightCounting.CGTrueT hT D T) :
    CuspReadG (GlobalTheory.RecT.recMapT T fun h => ParLawsT.locRecT hT h) := by
  rw [cuspReadG_iff_cuspReadT]
  exact GlobalTheory.RecT.cuspReadT_recMapT _ D T
    { isRecT := fun w => (GlobalTheory.RecT.isRecT_iff _).2 (ParLawsT.isRecT_locRecT hT _)
      e := C.e
      surj := C.surj
      zero := C.zero
      loc := fun a π w _ => C.loc a π w
      tw := C.tw
      inf := C.inf
      csd := C.csd }
end GlobalTheory.DefiniteBC.GoodModel
