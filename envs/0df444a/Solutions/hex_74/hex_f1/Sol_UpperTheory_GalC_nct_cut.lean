-- Prove2me | solution 1 for UpperTheory.GalC.nct_cut
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T02:48:21.616773+00:00
-- url     : https://prove2.me/submissions/190fbcf3-5af9-4acf-bcf2-5d54bd68a415

import Definitions.hex_ab.hex_86.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_Tie0CutOfTie0
import Definitions.hex_ab.hex_4f.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_CompatibilityTiesEigenRestriction
import Definitions.hex_26.hex_46.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_ExistsUnitOneAddGenerator
import Definitions.hex_3a.hex_b1.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_AdmissibleJOfRestricted
import Definitions.hex_3f.hex_99.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PrvG6OfAdmissibleStatement
import Definitions.hex_96.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ResidualRankPartExistsOfJointConditionStatement
import Definitions.hex_c2.hex_26.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CentralElementsFromIdempotentCoeffsStatement
import Definitions.hex_17.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TraceMemAdjoin
import Definitions.hex_12.hex_ef.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_FactsOfPre
import Theorems.hex_03.hex_80.Thm_Formalism_L2_SG_Pf_psi_eq
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_6b.hex_fd.Thm_GlobalTheory_CuspGL_psi_eq
import Theorems.hex_c8.hex_f4.Thm_GlobalTheory_EX_DC_HostExQW_imp
import Theorems.hex_96.hex_b4.Thm_GlobalTheory_EX_DC_HostWW_imp
import Theorems.hex_88.hex_aa.Thm_GlobalTheory_EX_DC_ObjC_imp
import Theorems.hex_69.hex_e8.Thm_GlobalTheory_EX_HostExP_imp
import Theorems.hex_89.hex_29.Thm_GlobalTheory_EX_HostExW_imp
import Theorems.hex_f4.hex_52.Thm_GlobalTheory_EX_KitExW_imp
import Theorems.hex_fa.hex_81.Thm_GlobalTheory_EX_KitEx_imp
import Theorems.hex_4e.hex_02.Thm_GlobalTheory_EX_OB_RecEx_imp
import Theorems.hex_1b.hex_7b.Thm_GlobalTheory_Mem_Top_EvG_imp
import Theorems.hex_6e.hex_4e.Thm_GlobalTheory_Mem_Top_LgOn_imp
import Theorems.hex_72.hex_ce.Thm_GlobalTheory_Mem_Top_RecAtG_imp
import Theorems.hex_fd.hex_dd.Thm_GlobalTheory_PtCore_SameTwist_twOf_eq
import Theorems.hex_9b.hex_4a.Thm_P2M_GlobalTheory_Mem_Top_large__imp_d2106af18c96
import Theorems.hex_6a.hex_84.Thm_ReciprocityTheory_ReducedBases_T2_Q_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.GalC
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain GlobalTheory Tr
variable {D : D7}
set_option maxHeartbeats 1000000
namespace UpperTheory.GalC
theorem _root_.solution (c : CutD D) {x : NChoice D} (h : NChTie D x) : NChTie (cut D c) (nchCut c x) :=
  { h with
    twOf_eq := fun a => h.twOf_eq a.1
    twSide_eq := fun a => h.twSide_eq a.1
    Q_eq := fun a => h.Q_eq a.1
    psi_eq := h.psi_eq.imp fun _ k => ⟨k.1, k.2.1, fun a => k.2.2 a.1⟩ }
end UpperTheory.GalC
