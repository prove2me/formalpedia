-- Prove2me | solution 1 for Kloosterman.norm_kloosterman_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:19:01.345698+00:00
-- url     : https://prove2.me/submissions/ab5b8c9a-d725-45f2-abcb-725b5b9b0a83

import Mathlib
import Definitions.hex_7b.hex_36.Def_KL_Basic

open Finset
open Kloosterman
variable {q : ℕ} [NeZero q]
theorem solution (a b : ZMod q) : ‖kloosterman a b‖ ≤ q.totient := by
  unfold kloosterman
  refine (norm_sum_le _ _).trans ?_
  simp [ZMod.card_units_eq_totient]
