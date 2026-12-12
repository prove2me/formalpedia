-- Prove2me | solution 2 for SandpileSharpHessianExt.sumFin_sub
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:12:45.125459+00:00
-- url     : https://prove2.me/submissions/dc34c425-58d6-4e24-abf3-b07e1f8e0de9

import Definitions.hex_eb.hex_ee.Def_SandpileSharpHessianExt_9EFAGT

open SandpileSharpHessianExt

theorem solution {n : Nat} (f g : Fin n → Int) :
    sumFin n (fun k => f k - g k) = sumFin n f - sumFin n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumFin]
    rw [ih (fun k => f ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩) (fun k => g ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩)]
    omega
