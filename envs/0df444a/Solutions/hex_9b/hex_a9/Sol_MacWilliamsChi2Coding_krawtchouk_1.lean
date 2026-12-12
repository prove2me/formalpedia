-- Prove2me | solution 1 for MacWilliamsChi2Coding.krawtchouk_1
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:35:30.202167+00:00
-- url     : https://prove2.me/submissions/4f15c437-41cf-4253-bb81-7aaa36ba737e

import Definitions.hex_38.hex_0c.Def_MacWilliamsChi2CodingCore_9Y783W
import Theorems.hex_3a.hex_c2.Thm_MacWilliamsChi2Coding_choose_one_right
import Theorems.hex_63.hex_ff.Thm_MacWilliamsChi2Coding_choose_zero_right

open MacWilliamsChi2Coding MacWilliamsChi2Coding.Q

theorem solution (n q x : Nat) (hx : x ≤ n) :
    krawtchouk n q 1 x = ((q : Int) - 1) * (n : Int) - (q : Int) * (x : Int) := by
  have hunf : krawtchouk n q 1 x =
      ((q : Int) - 1) * ((n - x : Nat) : Int) - (x : Int) := by
    simp [krawtchouk, sumRange, intPow, choose_zero_right, choose_one_right]
    omega
  rw [hunf]
  have hsub : ((n - x : Nat) : Int) = (n : Int) - (x : Int) := by omega
  rw [hsub]
  have h1 : ((q : Int) - 1) * ((n : Int) - (x : Int)) =
      ((q : Int) - 1) * (n : Int) - ((q : Int) - 1) * (x : Int) := Int.mul_sub _ _ _
  have h2 : ((q : Int) - 1) * (x : Int) = (q : Int) * (x : Int) - 1 * (x : Int) := Int.sub_mul _ _ _
  omega
