-- Prove2me | solution 1 for CutRankHarsanyiExt.spectral_p1_upper_and_quad_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T12:00:29.824852+00:00
-- url     : https://prove2.me/submissions/f4c31a2b-c090-4848-927e-2742c4244e02

import Definitions.hex_eb.hex_cb.Def_CutRankHarsanyiExt_94TSDS
import Theorems.hex_0b.hex_76.Thm_CutRankHarsanyiExt_dom_sumInt_le

open CutRankHarsanyiExt CutRankHarsanyiExt.ZPhi

theorem solution
    (p1 q1 : Int) (pRest qRest : List Int)
    (hdomRest : Dom pRest qRest)
    (U S a b : Int)
    (haU : a ≤ U) (hbU : b ≤ U) (habS : a + b = S) :
    p1 ≤ sumInt (p1 :: pRest) - (sumInt (q1 :: qRest) - q1) ∧
    a * a + b * b ≤ U * U + (S - U) * (S - U) := by
  have hle := dom_sumInt_le pRest qRest hdomRest
  constructor
  · simp only [sumInt]
    omega
  · have hprod : 0 ≤ (U - a) * (U - b) := Int.mul_nonneg (by omega) (by omega)
    have hdiff : U * U + (S - U) * (S - U) - (a * a + b * b) = 2 * ((U - a) * (U - b)) := by
      have hSU : S - U = a + b - U := by omega
      rw [hSU]
      have hexp1 : (a + b - U) * (a + b - U) =
          a * a + b * b + U * U + 2 * (a * b) - 2 * (a * U) - 2 * (b * U) := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.add_mul, Int.add_mul,
            Int.mul_add, Int.mul_add, Int.mul_add]
        rw [Int.mul_comm b a, Int.mul_comm U a, Int.mul_comm U b]
        omega
      have hexp2 : (U - a) * (U - b) = U * U - a * U - b * U + a * b := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm U b]
        omega
      rw [hexp1, hexp2]
      omega
    omega
