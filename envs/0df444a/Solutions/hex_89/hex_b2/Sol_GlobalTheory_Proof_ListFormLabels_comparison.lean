-- Prove2me | solution 1 for GlobalTheory.Proof.ListFormLabels.comparison
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:17:08.093492+00:00
-- url     : https://prove2.me/submissions/95c99d0e-2f7b-4d49-a891-9eda0c10ccaf

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_82.hex_60.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_BlockRootsCuspidal
import Definitions.hex_64.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ListFormLabels
import Theorems.hex_ef.hex_26.Thm_GlobalTheory_Proof_ListFormLabels_listForm_iff_forall
import Theorems.hex_b7.hex_93.Thm_GlobalTheory_Proof_ListFormLabels_labels_iff_listForm_good
import Theorems.hex_ea.hex_70.Thm_GlobalTheory_Proof_ListFormLabels_labels_of_listForm
import Theorems.hex_56.hex_9d.Thm_GlobalTheory_Proof_ListFormLabels_listForm_iff_labels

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
    (Formalism.MainNotions.ArithmeticCylinders.ArchimedeanSignatureMatching D ↔ ∀ σ k v, ListFormAt D σ k v) ∧
    (LabelsAndTameInertia D ↔ ∀ σ, D.nd.goodRow σ → ∀ k v, ListFormAt D σ k v) ∧
    (Formalism.MainNotions.ArithmeticCylinders.ArchimedeanSignatureMatching D → LabelsAndTameInertia D) ∧
    (GoodFTAll D → (Formalism.MainNotions.ArithmeticCylinders.ArchimedeanSignatureMatching D ↔ LabelsAndTameInertia D)) :=
  ⟨listForm_iff_forall D, labels_iff_listForm_good D, labels_of_listForm D, listForm_iff_labels D⟩
end GlobalTheory.Proof.ListFormLabels
