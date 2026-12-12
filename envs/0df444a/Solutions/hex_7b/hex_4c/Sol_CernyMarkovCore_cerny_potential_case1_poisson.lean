-- Prove2me | solution 1 for CernyMarkovCore.cerny_potential_case1_poisson
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:36:21.919333+00:00
-- url     : https://prove2.me/submissions/ecdf61b2-75c5-4709-bdaa-816f6b67a45b

import Definitions.hex_60.hex_d5.Def_CernyMarkovCore_93YRKE

open CernyMarkovCore

theorem solution (rL rR p q : Int) :
    let Q := p + q
    p * (cernyWrapPsi6 (rL + 1) (rR - 1) p Q - cernyWrapPsi6 rL rR p Q)
    = 6 * p * p * q := by
  dsimp only [cernyWrapPsi6]
  have hg : rL + 1 + (rR - 1) + 1 = rL + rR + 1 := by omega
  rw [hg]
  generalize binom3x6 (rL + rR + 1) * (p + q) * (p + q) = A
  generalize binom2x2 (rL + rR + 1) = B
  have e : (A + 3 * (B - 2 * (rR - 1)) * p * (p + q) + 6 * (rR - 1) * p * p)
           - (A + 3 * (B - 2 * rR) * p * (p + q) + 6 * rR * p * p)
           = 6 * p * q := by
    have s1 : B - 2 * (rR - 1) = (B - 2 * rR) + 2 := by omega
    rw [s1]
    have s2 : 3 * (B - 2 * rR + 2) * p * (p + q) - 3 * (B - 2 * rR) * p * (p + q)
        = 6 * p * (p + q) := by
      rw [← Int.sub_mul, ← Int.sub_mul]
      have : 3 * (B - 2 * rR + 2) - 3 * (B - 2 * rR) = 6 := by omega
      rw [this]
    have s3 : 6 * (rR - 1) * p * p - 6 * rR * p * p = -(6 * p * p) := by
      rw [← Int.sub_mul, ← Int.sub_mul]
      have : 6 * (rR - 1) - 6 * rR = -6 := by omega
      rw [this, Int.neg_mul, Int.neg_mul]
    have s4 : 6 * p * (p + q) + -(6 * p * p) = 6 * p * q := by
      rw [Int.mul_add]; omega
    omega
  rw [e]
  calc p * (6 * p * q) = (p * (6 * p)) * q := (Int.mul_assoc _ _ _).symm
    _ = (6 * p * p) * q := by
        have : p * (6 * p) = 6 * p * p := by
          rw [Int.mul_comm p (6 * p), Int.mul_assoc]
        rw [this]
