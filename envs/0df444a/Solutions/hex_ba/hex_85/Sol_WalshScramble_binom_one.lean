-- Prove2me | solution 1 for WalshScramble.binom_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T01:35:06.933618+00:00
-- url     : https://prove2.me/submissions/04217438-f8d9-465e-9411-725dc945af14

import Definitions.hex_20.hex_23.Def_WalshScrambleCore_9YJ8AT

open WalshScramble

theorem solution (n : Nat) : binom n 1 = n := by
  have lt : ∀ n k : Nat, n < k → binom n k = 0 := by
    intro n
    induction n with
    | zero => intro k h; obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k-1, by omega⟩; simp [binom]
    | succ m ih =>
      intro k h; obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k-1, by omega⟩
      simp [binom, ih j (by omega), ih (j+1) (by omega)]
  have h0 : ∀ n, binom n 0 = 1 := by intro n; cases n <;> simp [binom]
  induction n with
  | zero => simp [binom]
  | succ n ih => simp [binom, ih, h0]; omega
