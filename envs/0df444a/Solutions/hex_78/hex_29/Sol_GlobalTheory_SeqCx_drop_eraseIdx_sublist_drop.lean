-- Prove2me | solution 1 for GlobalTheory.SeqCx.drop_eraseIdx_sublist_drop
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:43:58.062263+00:00
-- url     : https://prove2.me/submissions/d4b2a2cb-b7e8-4681-ac59-6b3bea166cde

import Mathlib
import Definitions.hex_48.hex_97.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_SubClosed
import Definitions.hex_f4.hex_b3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_SeqChainBoundaryPrefixChain
import Definitions.hex_2a.hex_0e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_SeqChainCycleRetractionOfLinkExact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SeqCx Matrix
open Classical
noncomputable section
open GlobalTheory GlobalTheory.SeqCx
namespace GlobalTheory.SeqCx
theorem _root_.solution {V : Type} :
    ∀ (l : List V) (i k : ℕ), ((l.eraseIdx i).drop k).Sublist (l.drop k)
  | [], _, _ => by simp
  | a :: t, 0, 0 => by simp
  | a :: t, 0, k + 1 => by simpa using List.drop_sublist_drop_left t (Nat.le_succ k)
  | a :: t, i + 1, 0 => by simpa using List.eraseIdx_sublist (a :: t) (i + 1)
  | a :: t, i + 1, k + 1 => by simpa using solution t i k
end GlobalTheory.SeqCx
