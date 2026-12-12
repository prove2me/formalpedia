-- Prove2me | solution 1 for SetColoringErdosGyarfasSharp.countTuples_true
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:37:44.231293+00:00
-- url     : https://prove2.me/submissions/93b8f09d-8fc5-437c-816d-8ffe5ebc0376

import Definitions.hex_5e.hex_c2.Def_SetColoringErdosGyarfasSharpComplete_9XZARR

open SetColoringErdosGyarfasSharp

theorem solution (q k : Nat) :
    countTuples q k (fun _ => true) = q ^ k := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [countTuples, ih, sumFin]
    rw [sumNat_congr q _ (fun _ => q ^ m) (fun i hi => by simp [hi]), sumNat_const, Nat.pow_succ, Nat.mul_comm]
