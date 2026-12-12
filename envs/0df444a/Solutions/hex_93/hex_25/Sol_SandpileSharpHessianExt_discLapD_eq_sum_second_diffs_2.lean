-- Prove2me | solution 2 for SandpileSharpHessianExt.discLapD_eq_sum_second_diffs
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:15:03.965453+00:00
-- url     : https://prove2.me/submissions/3903a7a7-b23b-4b6c-9a67-236a3073c4a8

import Definitions.hex_eb.hex_ee.Def_SandpileSharpHessianExt_9EFAGT
import Theorems.hex_b5.hex_25.Thm_SandpileSharpHessianExt_sumFin_const
import Theorems.hex_99.hex_83.Thm_SandpileSharpHessianExt_sumFin_sub

open SandpileSharpHessianExt

theorem solution {d : Nat} (g : (Fin d → Int) → Int) (x : Fin d → Int) :
    discLapD g x = sumFin d (fun k => g (addBasis x k 1) + g (addBasis x k (-1)) - 2 * g x) := by
  unfold discLapD neighborSum
  rw [sumFin_sub, sumFin_const]
  have h1 : (d : Int) * (2 * g x) = 2 * (d : Int) * g x := by
    rw [← Int.mul_assoc, Int.mul_comm (d : Int) 2]
  omega
