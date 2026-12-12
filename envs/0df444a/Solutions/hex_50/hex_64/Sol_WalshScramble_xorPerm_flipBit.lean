-- Prove2me | solution 1 for WalshScramble.xorPerm_flipBit
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:35:52.471934+00:00
-- url     : https://prove2.me/submissions/db2dc55f-3466-4e1d-b92c-8935d412e90a

import Definitions.hex_20.hex_23.Def_WalshScrambleCore_9YJ8AT

open WalshScramble

theorem solution (τ β : Nat) (x : Nat → Bool) (α : Nat) :
    xorPerm τ (flipBit x β) α = flipBit (xorPerm τ x) (β ^^^ τ) α := by
  unfold xorPerm flipBit
  have hiff : (α ^^^ τ = β) ↔ (α = β ^^^ τ) := by
    constructor
    · intro h
      rw [← h, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    · intro h
      rw [h, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  by_cases h : α = β ^^^ τ
  · simp [h, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  · have h' : α ^^^ τ ≠ β := fun hc => h (hiff.mp hc)
    simp [h, h']
