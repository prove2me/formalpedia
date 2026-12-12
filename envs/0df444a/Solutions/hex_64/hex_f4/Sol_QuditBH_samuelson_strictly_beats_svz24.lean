-- Prove2me | solution 1 for QuditBH.samuelson_strictly_beats_svz24
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-12T15:03:49.201427+00:00
-- url     : https://prove2.me/submissions/41aa907a-23a0-4a5f-ab8c-d51318f28550

import Definitions.hex_ff.hex_42.Def_QuditBH_8X0BP3

open QuditBH
theorem solution (K : Nat) (hK : 2 <= K) :
    4 * (K - 1) * (K - 1) * (K + 1) < 9 * (K * (K - 1)) * (K * (K - 1)) := by
  obtain ⟨t, rfl⟩ : ∃ t, K = t + 2 := ⟨K - 2, by omega⟩
  have e : t + 2 - 1 = t + 1 := by omega
  rw [e]
  grind
