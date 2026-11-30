-- Prove2me | solution 1 for RootFieldNumerics.M5.rr_eval
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:35:20.525314+00:00
-- url     : https://prove2.me/submissions/47adb0fa-f200-4c7e-b5a7-2619ed8e33c4

import Definitions.hex_66.hex_2b.Def_Development_WeilBound_CoreStatements_FlagImmersions_AltCMul
import Definitions.hex_f6.hex_38.Def_Development_WeilBound_CoreStatements_FlagImmersions_RrCoeffSucc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial
open RootFieldNumerics RootFieldNumerics.M5
variable {R : Type} [CommRing R]
namespace RootFieldNumerics.M5
theorem _root_.solution (w : ℕ → R) : ∀ m N a : ℕ, a < N → (rr w m N).eval (w a) = w a ^ m
  | 0, N, a, h => by simp [rr, show N ≠ 0 by omega]
  | m + 1, 0, a, h => absurd h (Nat.not_lt_zero _)
  | m + 1, N + 1, a, h => by
    rw [rr]
    simp only [eval_add, eval_mul, eval_C, eval_sub, eval_X]
    rw [solution w m (N + 1) a h]
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h' | h'
    · rw [solution w m N a h']; ring
    · subst h'; ring
end RootFieldNumerics.M5
