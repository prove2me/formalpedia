-- Prove2me | solution 1 for GlobalTheory.Proof.ListFormLabels.labels_iff_listForm_good
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T03:56:12.762972+00:00
-- url     : https://prove2.me/submissions/d2d4ace7-13f4-4a64-8abf-8e2de21119f7

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_82.hex_60.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_BlockRootsCuspidal
import Definitions.hex_64.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ListFormLabels
import Theorems.hex_11.hex_99.Thm_GlobalTheory_Proof_ListFormLabels_clause_iff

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
    LabelsAndTameInertia D ↔ ∀ σ, D.nd.goodRow σ → ∀ k v, ListFormAt D σ k v :=
  forall_congr' fun σ => forall_congr' fun _ => forall_congr' fun k => forall_congr' fun v =>
    (clause_iff D σ k v).symm
end GlobalTheory.Proof.ListFormLabels
