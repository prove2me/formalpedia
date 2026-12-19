-- Prove2me | solution 1 for CompanionTheory.Groth.groth_of_cls
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T08:42:54.511691+00:00
-- url     : https://prove2.me/submissions/9f42a6b0-bddc-41ed-bebc-8e698e71ffaa

import Mathlib
import Definitions.hex_16.hex_a2.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_GrothendieckRingPolynomial_ClassGlEqClass
import Definitions.hex_ad.hex_87.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_GrothendieckRingPolynomial_ClassProductIrreducibleLeft
import Definitions.hex_7f.hex_29.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_GrothendieckRingPolynomial_MulClassBasisRight
import Definitions.hex_03.hex_05.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_GrothendieckRingPolynomial_ClassProductIrreducibleFold
import Definitions.hex_92.hex_28.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_GrothendieckRingPolynomial_ClassProductIrreducibleCast
import Definitions.hex_17.hex_a3.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_GrothendieckRingPolynomial_TriCoeFlattenDecW
import Definitions.hex_6e.hex_54.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_GrothendieckRingPolynomial_MultOne
import Definitions.hex_97.hex_02.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_GrothendieckRingPolynomial_JacquetFunctionalClass
import Definitions.hex_b0.hex_4f.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_GrothendieckRingPolynomial_JhMultSegCl
import Definitions.hex_5a.hex_2d.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_GrothendieckRingPolynomial_AltSum
import Definitions.hex_cd.hex_35.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_GrothendieckRingPolynomial_TriSupportedLe
import Definitions.hex_fe.hex_52.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_GrothendieckRingPolynomial_GrothOfCls
import Theorems.hex_c4.hex_63.Thm_CompanionTheory_Groth_altSum
import Theorems.hex_07.hex_92.Thm_CompanionTheory_Groth_assoc
import Theorems.hex_02.hex_8b.Thm_CompanionTheory_Groth_comm
import Theorems.hex_61.hex_1c.Thm_CompanionTheory_Groth_groth_of_steps
import Theorems.hex_01.hex_14.Thm_CompanionTheory_Groth_jCls
import Theorems.hex_f3.hex_49.Thm_CompanionTheory_Groth_jSeg
import Theorems.hex_de.hex_93.Thm_CompanionTheory_Groth_mulCls
import Theorems.hex_8b.hex_e2.Thm_CompanionTheory_Groth_multOne
import Theorems.hex_29.hex_03.Thm_CompanionTheory_Groth_one
import Theorems.hex_7f.hex_46.Thm_CompanionTheory_Groth_prodList
import Theorems.hex_e8.hex_f2.Thm_CompanionTheory_Groth_tri
import Theorems.hex_25.hex_ec.Thm_CompanionTheory_Groth_triAut
import Theorems.hex_a7.hex_82.Thm_CompanionTheory_Groth_uniTri
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_08.hex_e4.Thm_GlobalTheory_SmGL_IsProductIso_comm
import Theorems.hex_61.hex_68.Thm_GroundTheory_Automorphic_Parabolic_HasCentralChar_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory CompanionTheory.Groth
namespace CompanionTheory.Groth
theorem _root_.solution (H : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k], Cls k) :
    GlobalTheory.Published.GrothendieckRingPolynomial := by
  refine groth_of_steps (fun k _ _ _ _ => ?_) triAut uniTri
  have hm : MulCls k := by apply mulCls
  have ha : Assoc k := by apply assoc; exact hm
  have hc : Comm k := comm k
  have h1 : One k := by apply one
  have hl : ProdList k := by apply prodList; exact hm
  refine ⟨H k, hm, ha, hc, h1, hl, tri k (H k), ?_, by apply jCls, by apply jSeg, altSum k⟩
  apply multOne <;> first | exact H k | assumption
end CompanionTheory.Groth
