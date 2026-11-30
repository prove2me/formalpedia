-- Prove2me | solution 1 for GlobalTheory.Proof.ListFormLabels.listForm_iff_labels_and_bad
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:17:08.892994+00:00
-- url     : https://prove2.me/submissions/f82351fa-5102-4957-bb75-634abe0a1e69

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_82.hex_60.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_BlockRootsCuspidal
import Definitions.hex_64.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ListFormLabels
import Theorems.hex_b7.hex_93.Thm_GlobalTheory_Proof_ListFormLabels_labels_iff_listForm_good
import Theorems.hex_ea.hex_70.Thm_GlobalTheory_Proof_ListFormLabels_labels_of_listForm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.ListFormLabels
open Formalism.BasicNotions GlobalTheory.IndefiniteRowSideFullHecke.BlockRootsCuspidal
namespace GlobalTheory.Proof.ListFormLabels
theorem _root_.solution (D : D7) :
    Formalism.MainNotions.ArithmeticCylinders.ArchimedeanSignatureMatching D ↔
      LabelsAndTameInertia D ∧ ∀ σ, ¬ D.nd.goodRow σ → ∀ k v, ListFormAt D σ k v := by
  refine ⟨fun h => ⟨labels_of_listForm D h, fun σ _ k v => h σ k v⟩, fun ⟨h₁, h₂⟩ σ k v => ?_⟩
  by_cases hσ : D.nd.goodRow σ
  · exact (labels_iff_listForm_good D).1 h₁ σ hσ k v
  · exact h₂ σ hσ k v
end GlobalTheory.Proof.ListFormLabels
