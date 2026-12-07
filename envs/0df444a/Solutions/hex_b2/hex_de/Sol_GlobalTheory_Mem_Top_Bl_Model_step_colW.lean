-- Prove2me | solution 1 for GlobalTheory.Mem.Top.Bl.Model.step_colW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:20:06.948748+00:00
-- url     : https://prove2.me/submissions/640325a5-766d-43eb-ac03-5b76737e56fb

import Mathlib
import Definitions.hex_f7.hex_72.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PositionOfIntro
import Definitions.hex_93.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsOkPins
import Definitions.hex_c2.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsColumnInputAssembled
import Definitions.hex_db.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsColInJetsIn
import Definitions.hex_38.hex_67.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PinsCoordPre
import Definitions.hex_e5.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RayFieldLeAndExistsBaseStatement
import Definitions.hex_7e.hex_de.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NotConditionOfFalse
import Theorems.hex_c8.hex_a7.Thm_GlobalTheory_Mem_Top_Bl_Model_exists_preX
import Theorems.hex_ae.hex_a0.Thm_Formalism_L2_Col_exists_sel
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_29.hex_7e.Thm_Formalism_MainNotions_G_ColumnFamilies_Top_a2
import Theorems.hex_c8.hex_f4.Thm_GlobalTheory_EX_DC_HostExQW_imp
import Theorems.hex_96.hex_b4.Thm_GlobalTheory_EX_DC_HostWW_imp
import Theorems.hex_88.hex_aa.Thm_GlobalTheory_EX_DC_ObjC_imp
import Theorems.hex_69.hex_e8.Thm_GlobalTheory_EX_HostExP_imp
import Theorems.hex_89.hex_29.Thm_GlobalTheory_EX_HostExW_imp
import Theorems.hex_f4.hex_52.Thm_GlobalTheory_EX_KitExW_imp
import Theorems.hex_fa.hex_81.Thm_GlobalTheory_EX_KitEx_imp
import Theorems.hex_4e.hex_02.Thm_GlobalTheory_EX_OB_RecEx_imp
import Theorems.hex_f4.hex_51.Thm_GlobalTheory_EX_SzRow_imp
import Theorems.hex_99.hex_a1.Thm_GlobalTheory_Mem_Col2_InEx_lg_colIn
import Theorems.hex_a1.hex_d7.Thm_GlobalTheory_Mem_Col2_TrueColsTest_law0
import Theorems.hex_8a.hex_d5.Thm_GlobalTheory_Mem_Col2_TrueColsTest_laws
import Theorems.hex_0e.hex_87.Thm_GlobalTheory_Mem_Col2_exists_ambIn_ok
import Theorems.hex_1b.hex_7b.Thm_GlobalTheory_Mem_Top_EvG_imp
import Theorems.hex_6e.hex_4e.Thm_GlobalTheory_Mem_Top_LgOn_imp
import Theorems.hex_72.hex_ce.Thm_GlobalTheory_Mem_Top_RecAtG_imp
import Theorems.hex_10.hex_83.Thm_GlobalTheory_Mem_Top_evG_of_ev
import Theorems.hex_32.hex_f4.Thm_GlobalTheory_Mem_Top_ev_preX_frame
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
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.Top.Bl.Model
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top.GroupRetwisting NumberField IsDedekindDomain
namespace GlobalTheory.Mem.Top.Bl.Model
theorem _root_.solution (h2b : StandardLattice.SiegelMassRatioCM) : Step KPx (fun _ _ _ _ => True) fun _ B f T => Nonempty (ColW B f T) := by
  refine EvG.imp (evG_of_ev (ev_preX_frame h2b)) fun K _ _ _ _ hfr => (InEx.lg_colIn K).imp ?_
  rintro B f T hO h ⟨⟨δ, hδ⟩, hp⟩ - -
  obtain ⟨X₀⟩ := (hfr _ hO).1
  obtain ⟨X, hX, hc⟩ := exists_preX hO X₀ f.P
  obtain ⟨sel, hsel⟩ := Formalism.L2.Col.exists_sel B.fields
  obtain ⟨J, hJ⟩ := exists_ambIn_ok B.host
  obtain ⟨I, a1, a2, a3, a4, -⟩ := h.1 X hX sel hsel J hJ
  exact ⟨⟨X, I, a1, a2, a3, a4, ⟨hp, hc⟩, TrueColsTest.laws a1, TrueColsTest.law0 a1 _, δ, hδ, h.2.2, h.2.1⟩⟩
end GlobalTheory.Mem.Top.Bl.Model
