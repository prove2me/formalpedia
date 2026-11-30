-- Prove2me | solution 1 for GlobalTheory.T.subClosed_splitSeq_and_uniSeq_with_mem_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:28:33.915051+00:00
-- url     : https://prove2.me/submissions/8828070c-4c43-433c-95fb-a5910314338b

import Mathlib
import Definitions.hex_48.hex_97.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_SubClosed
import Definitions.hex_e6.hex_fe.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_SubClosedSplitSeqAndUniSeqWithMemIff
import Theorems.hex_35.hex_a3.Thm_GlobalTheory_SeqCx_mem_splitSeq_iff_pairwise
import Theorems.hex_4a.hex_70.Thm_GlobalTheory_SeqCx_splitSeq_sublist_closed
import Theorems.hex_70.hex_df.Thm_GlobalTheory_SeqCx_mem_uniSeq_iff_exists_split
import Theorems.hex_32.hex_9d.Thm_GlobalTheory_SeqCx_uniSeq_sublist_closed
import Theorems.hex_2f.hex_59.Thm_GlobalTheory_SeqCx_split_uni_closed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SeqCx Matrix
open GlobalTheory.SeqCx Matrix
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] (n : ℕ), SubClosed (splitSeq R n) ∧ SubClosed (uniSeq R n) ∧ (∀ l : List ((Fin n → R) × (Fin n → R)), l ∈ splitSeq R n ↔ (∀ y ∈ l, y.2 ⬝ᵥ y.1 = 1) ∧ l.Pairwise fun y z => y.2 ⬝ᵥ z.1 = 0 ∧ z.2 ⬝ᵥ y.1 = 0) ∧ (∀ w : List (Fin n → R), w ∈ uniSeq R n ↔ ∃ l ∈ splitSeq R n, l.map Prod.fst = w) := by
  first
  | exact @GlobalTheory.SeqCx.split_uni_closed
  | exact @GlobalTheory.SeqCx.uniSeq_sublist_closed
  | exact @GlobalTheory.SeqCx.mem_uniSeq_iff_exists_split
  | exact @GlobalTheory.SeqCx.splitSeq_sublist_closed
  | exact @GlobalTheory.SeqCx.mem_splitSeq_iff_pairwise
end _root_.GlobalTheory.T
