-- Prove2me | solution 1 for SandpileSharpHessianExt.discLapD_eq_sum_second_diffs
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T06:33:06.419131+00:00
-- url     : https://prove2.me/submissions/e0002282-c27a-407d-9906-abfbe029a193

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Definitions.hex_eb.hex_ee.Def_SandpileSharpHessianExt_9EFAGT

open SandpileSharpHessianExt

theorem sumFin_sub_const (n : Nat) (f : Fin n → Int) (c : Int) :
    sumFin n (fun k => f k - c) = sumFin n f - n * c := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin]
    rw [ih (fun k => f ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩)]
    push_cast; ring

theorem solution {d : Nat} (g : (Fin d → Int) → Int) (x : Fin d → Int) :
    discLapD g x = sumFin d (fun k => g (addBasis x k 1) + g (addBasis x k (-1)) - 2 * g x) := by
  rw [sumFin_sub_const]
  simp only [discLapD, neighborSum]
  ring
