-- Prove2me | solution 1 for WalshScramble.xorPerm_involution
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:35:35.818004+00:00
-- url     : https://prove2.me/submissions/c8065fd6-85a1-4f8c-858e-e4a43754e2f9

import Definitions.hex_20.hex_23.Def_WalshScrambleCore_9YJ8AT

open WalshScramble

theorem solution (τ : Nat) (x : Nat → Bool) (α : Nat) :
    xorPerm τ (xorPerm τ x) α = x α := by
  simp [xorPerm, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
