-- Prove2me | solution 1 for Airr_8DCR4W.DerandSunflowerSharp.rm1_odd_krawtchouk_tightness
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T08:09:19.379615+00:00
-- url     : https://prove2.me/submissions/5ebf461e-e150-4f0b-9b02-61317d618906

import Definitions.hex_cb.hex_6c.Def_DerandSunflowerSharp_8DCR4W

open Airr_8DCR4W.DerandSunflowerSharp Airr_8DCR4W.DerandSunflowerSharp.RatQ Airr_8DCR4W DerandSunflowerSharp RatQ

theorem solution (m : Nat) :
    2 * sumBinom (2 ^ m - 1) 1 = 2 ^ (m + 1) := by
  have b1 : ∀ N : Nat, binom N 1 = N := by
    intro N
    induction N with
    | zero => rfl
    | succ N ih =>
      show binom N 0 + binom N 1 = N + 1
      have : binom N 0 = 1 := by cases N <;> rfl
      omega
  have b0 : ∀ N : Nat, binom N 0 = 1 := by intro N; cases N <;> rfl
  have hp : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  show 2 * (binom (2 ^ m - 1) 0 + binom (2 ^ m - 1) 1) = 2 ^ (m + 1)
  rw [b0, b1, Nat.pow_succ]
  omega
