-- Prove2me | solution 1 for GlobalTheory.Mem.Top.Bl.step_colW_pinned
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T05:10:18.417927+00:00
-- url     : https://prove2.me/submissions/ce75d9cc-816d-4f30-9553-b03eefbed09c

import Mathlib
import Definitions.hex_a1.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TiedColumnData
import Definitions.hex_7e.hex_de.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NotConditionOfFalse
import Definitions.hex_7e.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JetsInOfIsTw
import Definitions.hex_30.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHalfSelectionSplitPlacesBase
import Definitions.hex_c2.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsColumnInputAssembled
import Definitions.hex_26.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepColWPinned
import Theorems.hex_a7.hex_83.Thm_GlobalTheory_Mem_Top_Bl_lg_vals_roots
import Theorems.hex_53.hex_95.Thm_Formalism_CountingSumsFrames_ParamsIProof_half
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_93.hex_c4.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SO_half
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
import Theorems.hex_29.hex_d4.Thm_GlobalTheory_FourthRootStd_half
import Theorems.hex_2d.hex_ed.Thm_GlobalTheory_Mem_Col2_InEx_exists_ram_of_mem_QE
import Theorems.hex_ae.hex_54.Thm_GlobalTheory_Mem_Col2_InEx_isTwist_of_mem_set
import Theorems.hex_99.hex_a1.Thm_GlobalTheory_Mem_Col2_InEx_lg_colIn
import Theorems.hex_a1.hex_d7.Thm_GlobalTheory_Mem_Col2_TrueColsTest_law0
import Theorems.hex_8a.hex_d5.Thm_GlobalTheory_Mem_Col2_TrueColsTest_laws
import Theorems.hex_30.hex_f2.Thm_GlobalTheory_Mem_Col2_TwEx_evLg_canonical
import Theorems.hex_55.hex_3c.Thm_GlobalTheory_Mem_FieldsLaws_fields_ok
import Theorems.hex_cf.hex_e9.Thm_GlobalTheory_Mem_Top_Bl_exists_half_selection_split_places
import Theorems.hex_1b.hex_7b.Thm_GlobalTheory_Mem_Top_EvG_imp
import Theorems.hex_a1.hex_b6.Thm_GlobalTheory_Mem_Top_EvG_inter
import Theorems.hex_6e.hex_4e.Thm_GlobalTheory_Mem_Top_LgOn_imp
import Theorems.hex_20.hex_be.Thm_GlobalTheory_Mem_Top_LgOn_inter
import Theorems.hex_72.hex_ce.Thm_GlobalTheory_Mem_Top_RecAtG_imp
import Theorems.hex_10.hex_83.Thm_GlobalTheory_Mem_Top_evG_of_ev
import Theorems.hex_32.hex_f4.Thm_GlobalTheory_Mem_Top_ev_preX_frame
import Theorems.hex_3c.hex_6b.Thm_GlobalTheory_ObjExCompare_Common_imp
import Theorems.hex_9b.hex_4a.Thm_P2M_GlobalTheory_Mem_Top_large__imp_d2106af18c96
import Theorems.hex_1a.hex_5c.Thm_P2M_GlobalTheory_Mem_Top_large__inter_5dff088e728b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting NumberField IsDedekindDomain
namespace GlobalTheory.Mem.Top.Bl
theorem _root_.solution (h2b : StandardLattice.SiegelMassRatioCM) :
    Step KPx (fun _ _ _ _ => True) fun K B f T => ∃ w : ColW B f T, Pinned K B f T w := by
  refine EvG.imp ((evG_of_ev (ev_preX_frame h2b)).inter (evG_of_ev TwEx.evLg_canonical)) fun K _ _ _ _ H => ?_
  refine ((H.2.inter (InEx.lg_colIn K)).inter (lg_vals_roots K)).imp ?_
  rintro B f T hO ⟨⟨hc, hl⟩, hv, hr⟩ ⟨⟨δ, hδ⟩, hp⟩ - -
  obtain ⟨X₀⟩ := (H.1 _ hO).1
  obtain ⟨Pv, d, hsel, habove, hhalf, hd1, hd2⟩ := exists_half_selection_split_places B
  obtain ⟨X, I, a1, pins, ht, hj, es, a2, a3, a4, -⟩ := hc hp ⟨X₀⟩ Pv hsel
  have hxi : ∀ a, I.xi a ∈ T.set f := fun a => a4 ▸ ⟨a, rfl⟩
  refine ⟨⟨X, I, a1, a2, a3, a4, pins, TrueColsTest.laws a1, TrueColsTest.law0 a1 _, δ, hδ, hl.2.2, hl.2.1⟩, ⟨?_⟩⟩
  refine
    { isTw := ht
      jets := hj
      hX := FieldsLaws.fields_ok B
      above := fun v => es ▸ habove v
      half := es ▸ hhalf
      d3b := d
      selectedPlacesAgree := ⟨fun v hv => es ▸ hd1 v hv, fun v hv => es ▸ hd2 v hv⟩
      vals := fun a P _ => hv _ (hxi a) P
      roots := fun a P hP => ?_ }
  have htw : Chr.IsTwist B.host I.S (I.xi a) := by
    rw [a3]
    exact InEx.isTwist_of_mem_set B f T _ (hxi a)
  obtain ⟨P', h1, h2⟩ := InEx.exists_ram_of_mem_QE B (es ▸ hsel) (I.tup a) htw (a1.xi_reads a) hP
  obtain ⟨ζ, hζ⟩ := hr _ (hxi a) P' h1
  refine ⟨ζ, ?_⟩
  rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, h2]
  exact hζ
end GlobalTheory.Mem.Top.Bl
