-- Prove2me | solution 1 for TrifferentV2.allWords_length
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:29:22.06281+00:00
-- url     : https://prove2.me/submissions/9ea35dbc-6128-46b2-ac67-d358b8e2894c

import Definitions.hex_75.hex_a9.Def_TrifferentV2_9S3TDX

open TrifferentV2 TrifferentV2.F9

theorem solution (n : Nat) : (allWords n).length = 3 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [allWords, List.length_append, List.length_map, ih, Nat.pow_succ]
    omega
