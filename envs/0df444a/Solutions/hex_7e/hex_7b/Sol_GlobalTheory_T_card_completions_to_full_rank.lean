-- Prove2me | solution 1 for GlobalTheory.T.card_completions_to_full_rank
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:27:25.264213+00:00
-- url     : https://prove2.me/submissions/ea6c3b70-a4f6-42ac-a61f-84709c849c80

import Mathlib
import Definitions.hex_f7.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CardCompletionsToFullRank
import Mathlib
import Definitions.hex_db.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JpUnif
import Definitions.hex_3c.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CardCompletionsToFullRankStatement
import Theorems.hex_e5.hex_fe.Thm_GlobalTheory_CompanionTheory_Jp_CntCols_card_completions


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
theorem _root_.solution : ∀ (k : Type) [Field k] [Fintype k] (n ρ : ℕ) (D : Matrix (Fin n) (Fin n) k), D.rank = ρ →
    Nat.card {C : Matrix (Fin n) (Fin n) k // (Matrix.fromCols C D).rank = n} =
      Fintype.card k ^ (n * ρ) * ∏ j ∈ Finset.range (n - ρ), (Fintype.card k ^ n - Fintype.card k ^ j) := by
  first | exact @GlobalTheory.CompanionTheory.Jp.CntCols.card_completions | exact GlobalTheory.CompanionTheory.Jp.CntCols.card_completions | (intros; apply GlobalTheory.CompanionTheory.Jp.CntCols.card_completions <;> assumption)
end _root_.GlobalTheory.T
