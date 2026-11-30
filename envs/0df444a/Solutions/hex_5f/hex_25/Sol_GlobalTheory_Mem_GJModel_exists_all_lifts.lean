-- Prove2me | solution 1 for GlobalTheory.Mem.GJModel.exists_all_lifts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:12:02.09283+00:00
-- url     : https://prove2.me/submissions/592cd8f4-cea9-4d24-960c-c0b16ba54976

import Mathlib
import Definitions.hex_65.hex_40.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ResCharThetaJetPlaceDegOne
import Definitions.hex_89.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RowsRestWordColumnUnitBaseTuple
import Definitions.hex_88.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ConstMapInjective
import Definitions.hex_68.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsAllLifts
import Theorems.hex_dc.hex_fa.Thm_GlobalTheory_Mem_GJModel_exists_of_jet
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.GJModel
open Formalism.BasicNotions NumberField IsDedekindDomain
namespace GlobalTheory.Mem.GJModel
theorem _root_.solution (B : Base) (C : Cols B) (cd : CDHaar) (u : B.Word)
    (hu : ∀ j, j ≤ B.R.m → Nonempty ((C.mem u).C.cls j)) :
    ∃ G : GJStage B C, G.cd = cd ∧ Nonempty G.jet.Sit ∧
      (∀ j, 1 ≤ j → j ≤ B.R.m → ∃ i, G.jet.jOf i = j) ∧ ∀ u w h, (G.gat u w h).FinClasses := by
  obtain ⟨G, -, hcd, hj, -, hfin⟩ := exists_of_jet B C (fun _ => 1) (fun _ => one_pos) cd
    (jetOn B.host {j | 1 ≤ j ∧ j ≤ B.R.m} (fun _ h => h)) (gxOne B)
    (fun i => ⟨u, hu _ (le_trans (Nat.sub_le _ _) i.2.2), hu _ i.2.2⟩) (fun i => i.elim)
  have hm := B.R.two_le_m
  refine ⟨G, hcd, ?_, ?_, hfin⟩
  · rw [hj]; exact ⟨⟨1, le_rfl, by omega⟩⟩
  · rw [hj]; exact fun j h1 h2 => ⟨⟨j, h1, h2⟩, rfl⟩
end GlobalTheory.Mem.GJModel
