-- Prove2me | solution 1 for ParityEntropyCodeV3.walsh_add_pow2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T13:57:21.464552+00:00
-- url     : https://prove2.me/submissions/372a354f-15b0-4c7b-855b-aac59defb45e

import Definitions.hex_11.hex_05.Def_ParityEntropyCodeV3_9WDAA5
import Theorems.hex_c0.hex_0c.Thm_ParityEntropyCodeV3_shift_add_pow2_low

open ParityEntropyCodeV3

theorem solution (n S x : Nat) :
    walsh n S (x + 2 ^ n) = walsh n S x := by
  suffices ∀ k, k ≤ n -> walsh k S (x + 2 ^ n) = walsh k S x from this n (Nat.le_refl n)
  intro k hk
  induction k with
  | zero => rfl
  | succ j ih =>
    simp only [walsh]
    rw [ih (by omega)]
    unfold spinBit
    rw [shift_add_pow2_low n x j (by omega)]
