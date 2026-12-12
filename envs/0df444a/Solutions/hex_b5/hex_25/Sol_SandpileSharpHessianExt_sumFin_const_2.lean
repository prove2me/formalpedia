-- Prove2me | solution 2 for SandpileSharpHessianExt.sumFin_const
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:13:01.534755+00:00
-- url     : https://prove2.me/submissions/492df8dc-0f4a-4630-b35e-ba486c603cc7

import Definitions.hex_eb.hex_ee.Def_SandpileSharpHessianExt_9EFAGT

open SandpileSharpHessianExt

theorem solution {n : Nat} (c : Int) :
    sumFin n (fun _ => c) = (n : Int) * c := by
  induction n with
  | zero => simp [sumFin]
  | succ m ih =>
    simp only [sumFin]
    rw [ih]
    have hcast : ((m + 1 : Nat) : Int) = (m : Int) + 1 := Int.natCast_succ m
    rw [hcast, Int.add_mul, Int.one_mul]
