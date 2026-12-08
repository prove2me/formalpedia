-- Prove2me | solution 1 for F128ChebyshevPrismCoronaCore.corona_Q_core_det
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T22:24:19.890647+00:00
-- url     : https://prove2.me/submissions/e297c553-89c0-4ee7-b9f3-059324779b94

import Definitions.hex_b9.hex_f2.Def_ChebyshevPrismCoronaSNFCore_911900

open F128ChebyshevPrismCoronaCore

theorem solution (q m : Int) :
    0 - (-(2 * m - 1) * q - m * (2 * m - 2)) * (-(m - 1)) =
      -((m - 1) * ((2 * m - 1) * q + 2 * m * (m - 1))) := by
  have h1 : m * (2 * m - 2) = 2 * m * (m - 1) := by
    rw [Int.mul_sub, Int.mul_sub, ← Int.mul_assoc, Int.mul_comm m 2, Int.mul_assoc, Int.mul_one]
  have h2 : (-(2 * m - 1) * q - 2 * m * (m - 1)) = -((2 * m - 1) * q + 2 * m * (m - 1)) := by
    rw [Int.neg_mul]
    omega
  rw [h1, h2, Int.neg_mul_neg, Int.zero_sub, Int.mul_comm]
