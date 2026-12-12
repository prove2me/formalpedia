-- Prove2me | solution 2 for BesselTuranWronskianV3.sum1N_sub
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:14:49.965584+00:00
-- url     : https://prove2.me/submissions/efbecb61-c2e7-4698-8734-5e9752f792e4

import Definitions.hex_35.hex_64.Def_BesselTuranWronskianV3_8YDVC2

open BesselTuranWronskianV3

theorem solution (N : Nat) (f g : Nat -> Int) :
    sum1N N (fun k => f k - g k) = sum1N N f - sum1N N g := by
  induction N with
  | zero => rfl
  | succ k ih => simp [sum1N, ih]; omega
