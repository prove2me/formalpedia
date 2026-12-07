-- Prove2me | solution 1 for GlobalTheory.Mem.Top.Bl.Model.exists_colW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:05:36.718307+00:00
-- url     : https://prove2.me/submissions/6ca04d65-a867-46cd-8783-a12987574da0

import Mathlib
import Definitions.hex_f7.hex_72.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PositionOfIntro
import Definitions.hex_93.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsOkPins
import Definitions.hex_c2.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsColumnInputAssembled
import Definitions.hex_db.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsColInJetsIn
import Definitions.hex_38.hex_67.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PinsCoordPre
import Definitions.hex_e5.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RayFieldLeAndExistsBaseStatement
import Definitions.hex_7e.hex_de.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NotConditionOfFalse
import Theorems.hex_b2.hex_de.Thm_GlobalTheory_Mem_Top_Bl_Model_step_colW
import Theorems.hex_f5.hex_76.Thm_GlobalTheory_Mem_Top_Bl_Model_baseCond_KPx
import Theorems.hex_14.hex_3c.Thm_GlobalTheory_Mem_Top_Bl_Model_not_step_false
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_96.hex_2d.Thm_GlobalTheory_Mem_Top_Bl_StepW_of_all
import Theorems.hex_8d.hex_b9.Thm_GlobalTheory_Mem_Top_Bl_StepW_trans
import Theorems.hex_e9.hex_94.Thm_GlobalTheory_Mem_Top_GroupRetwisting_Step_of_all
import Theorems.hex_c5.hex_6e.Thm_GlobalTheory_Mem_Top_GroupRetwisting_Step_trans
import Theorems.hex_03.hex_fd.Thm_GlobalTheory_ThetaMove_Dom_trans
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.Top.Bl.Model
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top.GroupRetwisting NumberField IsDedekindDomain
namespace GlobalTheory.Mem.Top.Bl.Model
theorem _root_.solution (hH : DC.HostExQ) (hLP : LevelPrime) (h2b : StandardLattice.SiegelMassRatioCM) (hR : GlobalTheory.NT.RayField)
    (hP : GlobalTheory.Published.PrincipalIdealSt) (hA : GlobalTheory.Published.CMCurveGoodOutsidePrimeSt) :
    ∃ (K : Ctx) (B : Base) (f : Fr B.toPre) (T : TwDat B), K.Over B.toPre ∧ KPx B f ∧ Forced K B T ∧ Nonempty (ColW B f T) := by
  by_contra h
  refine not_step_false hH hLP h2b (baseCond_KPx h2b hR hP hA) ((step_colW h2b).trans (Step.of_all ?_))
  exact fun K B f T a b c d => h ⟨K, B, f, T, a, b, c, d⟩
end GlobalTheory.Mem.Top.Bl.Model
