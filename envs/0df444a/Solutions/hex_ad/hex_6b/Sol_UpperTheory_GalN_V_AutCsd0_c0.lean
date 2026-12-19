-- Prove2me | solution 1 for UpperTheory.GalN.V.AutCsd0.c0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T17:54:16.808808+00:00
-- url     : https://prove2.me/submissions/0e60fd48-d7b1-4fc7-b7a5-b046376b1374

import Definitions.hex_ad.hex_39.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AdmissibleResidues_AdmissibleRankThreeStrengthen
import Definitions.hex_fa.hex_61.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AdmissibleResidues_LocDefs
import Definitions.hex_08.hex_e6.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AdmissibleResidues_CharpolyConjugation_CharpolyConjGlAlt
import Definitions.hex_be.hex_8b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AdmissibleResidues_CharpolyConjugation_IsRootCharpolySmul
import Definitions.hex_cb.hex_89.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AdmissibleResidues_CharpolyConjugation_CharpolyRootPow
import Definitions.hex_58.hex_5b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AdmissibleResidues_CharpolyConjugation_Wdown
import Definitions.hex_83.hex_db.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AdmissibleResidues_CharpolyConjugation_Wread
import Definitions.hex_e2.hex_a9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_IsAlgChar
import Definitions.hex_08.hex_54.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_LevelIso
import Definitions.hex_20.hex_d4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_SymmetricCubeIrreducible
import Definitions.hex_27.hex_cd.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AdmissibleResidues_WitApi
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_2b.hex_2d.Thm_Formalism_MainNotions_DIV_Ev_imp
import Theorems.hex_c8.hex_f4.Thm_GlobalTheory_EX_DC_HostExQW_imp
import Theorems.hex_96.hex_b4.Thm_GlobalTheory_EX_DC_HostWW_imp
import Theorems.hex_88.hex_aa.Thm_GlobalTheory_EX_DC_ObjC_imp
import Theorems.hex_69.hex_e8.Thm_GlobalTheory_EX_HostExP_imp
import Theorems.hex_89.hex_29.Thm_GlobalTheory_EX_HostExW_imp
import Theorems.hex_f4.hex_52.Thm_GlobalTheory_EX_KitExW_imp
import Theorems.hex_fa.hex_81.Thm_GlobalTheory_EX_KitEx_imp
import Theorems.hex_4e.hex_02.Thm_GlobalTheory_EX_OB_RecEx_imp
import Theorems.hex_f4.hex_51.Thm_GlobalTheory_EX_SzRow_imp
import Theorems.hex_73.hex_75.Thm_GlobalTheory_Fc_RowE_imp
import Theorems.hex_77.hex_e2.Thm_GlobalTheory_Fc_Row_imp
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_1b.hex_7b.Thm_GlobalTheory_Mem_Top_EvG_imp
import Theorems.hex_6e.hex_4e.Thm_GlobalTheory_Mem_Top_LgOn_imp
import Theorems.hex_72.hex_ce.Thm_GlobalTheory_Mem_Top_RecAtG_imp
import Theorems.hex_3c.hex_6b.Thm_GlobalTheory_ObjExCompare_Common_imp
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_9b.hex_4a.Thm_P2M_GlobalTheory_Mem_Top_large__imp_d2106af18c96


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N Polynomial GlobalTheory GlobalTheory.WeilDeligne GlobalTheory.CuspRep GlobalTheory.LocGL GlobalTheory.LocLanglands GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open UpperTheory UpperTheory.GalN UpperTheory.GalN.V
variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] {l : ℕ} [Fact l.Prime] {n : ℕ}
  {ι : Qbar l ≃+* ℂ} {r r' : G F Ω →* GL (Fin n) (Qbar l)}
namespace UpperTheory.GalN.V
namespace AutCsd0
theorem _root_.solution [IsCMField F] (h : AutCsd0 ι r) : IsRegAlgAutomorphicAttached ι r := h.imp fun _ k => ⟨k.1, k.2.2⟩
end AutCsd0
end UpperTheory.GalN.V
