-- Prove2me | solution 1 for F128ChebyshevPrismCoronaCore.corona_L_pivot_cancel
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T22:23:29.696774+00:00
-- url     : https://prove2.me/submissions/12baca9f-c9fa-43b5-8992-3cc34ce1b91a

import Definitions.hex_b9.hex_f2.Def_ChebyshevPrismCoronaSNFCore_911900

open F128ChebyshevPrismCoronaCore

theorem solution (lam m : Int) :
    m * (m * lam + (m * m - 1)) - (m * m - 1) * (lam + m) = lam := by
  have ha : m * (m * lam) = (m * m) * lam := (Int.mul_assoc m m lam).symm
  have hb : m * (m * m - 1) = m * (m * m) - m := by rw [Int.mul_sub, Int.mul_one]
  have hc : m * (m * m) = (m * m) * m := (Int.mul_assoc m m m).symm
  have hd : (m * m - 1) * (lam + m) = (m * m) * lam + (m * m) * m - (lam + m) := by
    rw [Int.sub_mul, Int.one_mul, Int.mul_add]
  rw [Int.mul_add, ha, hb, hc, hd]
  omega
