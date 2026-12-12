-- Prove2me | solution 1 for WalshScramble.testBit_xor_sign
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:36:09.044406+00:00
-- url     : https://prove2.me/submissions/762dce2e-4c2e-4af0-8c8f-bb6c8cf7e6d3

import Definitions.hex_20.hex_23.Def_WalshScrambleCore_9YJ8AT

open WalshScramble

theorem solution (α τ j : Nat) :
    walshChar j (α ^^^ τ) = walshChar j α * walshChar j τ := by
  unfold walshChar
  rw [Nat.testBit_xor]
  unfold bitSign
  cases Nat.testBit α j <;> cases Nat.testBit τ j <;> decide
