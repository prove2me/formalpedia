-- Prove2me | solution 1 for GlobalTheory.Proof.ListFormLabels.listForm_iff_labels
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T04:20:15.708325+00:00
-- url     : https://prove2.me/submissions/38910425-72da-4c33-9023-02b9f91aa6be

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
theorem _root_.solution (D : D7) (hD : GoodFTAll D) :
    Formalism.MainNotions.ArithmeticCylinders.ArchimedeanSignatureMatching D ↔ LabelsAndTameInertia D :=
  ⟨labels_of_listForm D, fun h σ k v => (labels_iff_listForm_good D).1 h σ (hD σ) k v⟩
end GlobalTheory.Proof.ListFormLabels
