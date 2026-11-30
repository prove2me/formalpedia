-- Prove2me | solution 1 for GlobalTheory.T.card_rank_lower_left_eq_lower_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T15:18:12.268454+00:00
-- url     : https://prove2.me/submissions/dd92cbf5-e4d5-4b98-9adf-badcf98fd2e4

import Mathlib
import Definitions.hex_f1.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CardRankLowerLeftEqLowerRight
import Mathlib
import Definitions.hex_db.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JpUnif
import Definitions.hex_75.hex_79.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CardRankLowerLeftEqLowerRightStatement
import Theorems.hex_27.hex_bd.Thm_GlobalTheory_CompanionTheory_Jp_CntSwap_card_lower_left_rank_eq_card_lower_right_rank


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.CompanionTheory.Jp
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] [Fintype k] (n i : ℕ),
    Nat.card {g : GL (Ix n) k // (lowerLeftBlock g).rank = i} = Nat.card {g : GL (Ix n) k // (dBlk g).rank = i} := by
  first | exact @GlobalTheory.CompanionTheory.Jp.CntSwap.card_lower_left_rank_eq_card_lower_right_rank | exact GlobalTheory.CompanionTheory.Jp.CntSwap.card_lower_left_rank_eq_card_lower_right_rank | (intros; apply GlobalTheory.CompanionTheory.Jp.CntSwap.card_lower_left_rank_eq_card_lower_right_rank <;> assumption)
end _root_.GlobalTheory.T
