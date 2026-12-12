-- Prove2me | solution 1 for SandpileSharpHessianExt.sumFin_sub
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T06:15:20.08269+00:00
-- url     : https://prove2.me/submissions/4524cc0c-3cb3-44ff-98b5-8f3dc467a78e

import Definitions.hex_eb.hex_ee.Def_SandpileSharpHessianExt_9EFAGT

open SandpileSharpHessianExt

theorem solution {n : Nat} (f g : Fin n → Int) :
    sumFin n (fun k => f k - g k) = sumFin n f - sumFin n g := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin]
    rw [ih]; omega
