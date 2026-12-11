-- Prove2me | solution 1 for FeigeMatrix.traceless_frobenius_core
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:25:01.888354+00:00
-- url     : https://prove2.me/submissions/5deac4f2-2f7c-4e42-997e-70ff2c86a2c1

import Definitions.hex_d8.hex_b0.Def_FeigeMatrix_9B98XN
import Theorems.hex_ff.hex_9b.Thm_FeigeMatrix_list_cauchy_schwarz

open FeigeMatrix

theorem solution (eta1 : Int) (rest : List Int)
    (htrace : sumInt rest = -eta1) :
    ((rest.length : Int) + 1) * (eta1 * eta1) <=
      (rest.length : Int) * (eta1 * eta1 + sumSqInt rest) := by
  have hcs := list_cauchy_schwarz rest
  rw [htrace] at hcs
  have hneg : (-eta1) * (-eta1) = eta1 * eta1 := Int.neg_mul_neg eta1 eta1
  rw [hneg] at hcs
  rw [Int.add_mul, Int.one_mul, Int.mul_add]
  omega
