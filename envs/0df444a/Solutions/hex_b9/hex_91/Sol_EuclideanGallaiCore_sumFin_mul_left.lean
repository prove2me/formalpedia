-- Prove2me | solution 1 for EuclideanGallaiCore.sumFin_mul_left
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T02:27:28.163381+00:00
-- url     : https://prove2.me/submissions/62529d75-8b5c-4d41-9e00-2dee44fbbbe0

import Definitions.hex_1d.hex_32.Def_EuclideanGallaiCore_8K0SN8

open EuclideanGallaiCore

theorem solution {d : Nat} (c : Int) (f : Fin d → Int) :
    sumFin (fun i => c * f i) = c * sumFin f := by
  induction d with
  | zero => unfold sumFin; exact (Int.mul_zero c).symm
  | succ d ih => unfold sumFin; rw [ih (fun i => f i.castSucc), Int.mul_add]
