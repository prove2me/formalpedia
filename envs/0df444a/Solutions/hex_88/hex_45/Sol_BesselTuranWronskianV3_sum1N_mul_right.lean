-- Prove2me | solution 1 for BesselTuranWronskianV3.sum1N_mul_right
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:15:23.693328+00:00
-- url     : https://prove2.me/submissions/897456e3-8915-4312-bc36-88765f25a05d

import Definitions.hex_35.hex_64.Def_BesselTuranWronskianV3_8YDVC2

open BesselTuranWronskianV3

theorem solution (N : Nat) (f : Nat -> Int) (c : Int) :
    sum1N N (fun k => f k * c) = sum1N N f * c := by
  induction N with
  | zero => simp [sum1N]
  | succ k ih => simp [sum1N, ih, Int.add_mul]
