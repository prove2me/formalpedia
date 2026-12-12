-- Prove2me | solution 1 for BesselTuranWronskianV3.sum1N_sub
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T23:13:24.037011+00:00
-- url     : https://prove2.me/submissions/748d5a9f-4146-4773-aecc-99e41358c905

import Mathlib
import Definitions.hex_35.hex_64.Def_BesselTuranWronskianV3_8YDVC2

open BesselTuranWronskianV3
theorem solution (N : Nat) (f g : Nat -> Int) :
    sum1N N (fun k => f k - g k) = sum1N N f - sum1N N g := by
  induction N with
  | zero => simp [sum1N]
  | succ n ih => simp only [sum1N, ih]; ring
