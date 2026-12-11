-- Prove2me | solution 1 for TapeMulV2.newtonStep_halving
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T16:05:31.289016+00:00
-- url     : https://prove2.me/submissions/2ee4e267-8f7e-4e92-8783-cb08cef375fa

import Definitions.hex_3f.hex_f6.Def_TapeMultiplicationV2_927T02

open TapeMulV2 TapeMulV2.DyadicVec TapeMulV2.DyadicMat DyadicVec DyadicMat

theorem solution (N r d : Nat) (hup : N < (r + 1) * (r + 1)) (hd : 1 ≤ d) :
    newtonStep N (r + d) ≤ r + d / 2 := by
  unfold newtonStep
  have hmul : (r + 1) * (r + 1) ≤ (r + d) * (r + 1) :=
    Nat.mul_le_mul_right (r + 1) (Nat.add_le_add_left hd r)
  have hlt : N < (r + d) * (r + 1) := Nat.lt_of_lt_of_le hup hmul
  have hdiv : N / (r + d) ≤ r := by
    have hlt' : N / (r + d) < r + 1 := Nat.div_lt_of_lt_mul hlt
    omega
  omega
