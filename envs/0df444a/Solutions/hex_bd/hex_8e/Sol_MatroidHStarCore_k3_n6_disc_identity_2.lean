-- Prove2me | solution 2 for MatroidHStarCore.k3_n6_disc_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:34:21.267086+00:00
-- url     : https://prove2.me/submissions/178da6df-4857-4da6-9456-1746a933fa9d

import Definitions.hex_27.hex_cd.Def_MatroidHStarCore_8JKS0W

open MatroidHStarCore

theorem solution (lam : Int) :
    (14 - lam) ^ 2 - 4 * (34 - 4 * lam) = (lam - 6) ^ 2 + 24 := by
  have h1 : (14 - lam) ^ 2 = (14 - lam) * (14 - lam) := by simp [Int.pow_succ]
  have h2 : (lam - 6) ^ 2 = (lam - 6) * (lam - 6) := by simp [Int.pow_succ]
  rw [h1, h2, Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.sub_mul, Int.mul_sub, Int.mul_sub]
  omega
