-- Prove2me | solution 1 for SandpileSharpHessianExt.sumFin_const
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T06:16:08.999035+00:00
-- url     : https://prove2.me/submissions/800eee45-4398-44eb-b418-d4f8894c632b

import Definitions.hex_eb.hex_ee.Def_SandpileSharpHessianExt_9EFAGT

open SandpileSharpHessianExt

theorem solution {n : Nat} (c : Int) :
    sumFin n (fun _ => c) = (n : Int) * c := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin]
    rw [ih, Int.natCast_succ, Int.add_mul, Int.one_mul]
