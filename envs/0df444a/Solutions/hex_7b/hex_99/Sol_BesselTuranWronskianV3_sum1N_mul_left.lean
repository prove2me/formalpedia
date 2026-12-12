-- Prove2me | solution 1 for BesselTuranWronskianV3.sum1N_mul_left
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:15:06.81314+00:00
-- url     : https://prove2.me/submissions/b20d3d71-1c8b-497e-ae99-ec70bba56d3c

import Definitions.hex_35.hex_64.Def_BesselTuranWronskianV3_8YDVC2

open BesselTuranWronskianV3

theorem solution (N : Nat) (c : Int) (f : Nat -> Int) :
    sum1N N (fun k => c * f k) = c * sum1N N f := by
  induction N with
  | zero => simp [sum1N]
  | succ k ih => simp [sum1N, ih, Int.mul_add]
