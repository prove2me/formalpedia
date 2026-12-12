-- Prove2me | solution 2 for YM247.parabolic_action_upper_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:22:34.159714+00:00
-- url     : https://prove2.me/submissions/2ee835e0-b95b-4a9c-bb0b-6da3e63dc1f7

import Definitions.hex_1e.hex_08.Def_Core_8FR9F1
import Theorems.hex_0d.hex_7b.Thm_YM247_int_sq_nonneg

set_option maxRecDepth 200000
open YM247

theorem solution (gamma betaF r s : Int) :
    4 * gamma * (betaF * r - gamma * (r * r + s * s)) ≤ betaF * betaF := by
  have h1 : 0 ≤ (betaF - 2 * gamma * r) * (betaF - 2 * gamma * r) := int_sq_nonneg _
  have h2 : 0 ≤ (2 * gamma * s) * (2 * gamma * s) := int_sq_nonneg _
  have h22 : (2 : Int) * 2 = 4 := rfl
  have h2g : (2 * gamma) * (2 * gamma) = 4 * gamma * gamma := by
    rw [Int.mul_assoc 2 gamma (2 * gamma), Int.mul_comm gamma (2 * gamma),
        ← Int.mul_assoc 2 (2 * gamma) gamma, ← Int.mul_assoc 2 2 gamma, h22]
  have e1 : (betaF - 2 * gamma * r) * (betaF - 2 * gamma * r)
      = betaF * betaF - 4 * gamma * betaF * r + 4 * gamma * gamma * (r * r) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have c1 : betaF * (2 * gamma * r) = 2 * (gamma * betaF * r) := by
      rw [← Int.mul_assoc, Int.mul_comm betaF (2 * gamma), Int.mul_assoc 2 gamma betaF,
          Int.mul_assoc 2 (gamma * betaF) r]
    have c2 : 2 * gamma * r * betaF = 2 * (gamma * betaF * r) := by
      rw [Int.mul_assoc 2 gamma r, Int.mul_assoc 2 (gamma * r) betaF,
          Int.mul_assoc gamma r betaF, Int.mul_comm r betaF, ← Int.mul_assoc gamma betaF r]
    have c4 : 4 * gamma * betaF * r = 4 * (gamma * betaF * r) := by
      rw [Int.mul_assoc 4 gamma betaF, Int.mul_assoc 4 (gamma * betaF) r]
    have c3 : (2 * gamma * r) * (2 * gamma * r) = 4 * gamma * gamma * (r * r) := by
      rw [Int.mul_assoc (2 * gamma) r (2 * gamma * r),
          ← Int.mul_assoc r (2 * gamma) r,
          Int.mul_comm r (2 * gamma),
          Int.mul_assoc (2 * gamma) r r,
          ← Int.mul_assoc (2 * gamma) (2 * gamma) (r * r), h2g]
    rw [c1, c2, c3, c4]
    omega
  have e2 : (2 * gamma * s) * (2 * gamma * s) = 4 * gamma * gamma * (s * s) := by
    rw [Int.mul_assoc (2 * gamma) s (2 * gamma * s),
        ← Int.mul_assoc s (2 * gamma) s,
        Int.mul_comm s (2 * gamma),
        Int.mul_assoc (2 * gamma) s s,
        ← Int.mul_assoc (2 * gamma) (2 * gamma) (s * s), h2g]
  have e3 : 4 * gamma * (betaF * r - gamma * (r * r + s * s))
      = 4 * gamma * betaF * r - 4 * gamma * gamma * (r * r) - 4 * gamma * gamma * (s * s) := by
    rw [Int.mul_sub, Int.mul_add, Int.mul_add]
    have c1 : 4 * gamma * (betaF * r) = 4 * gamma * betaF * r := (Int.mul_assoc (4 * gamma) betaF r).symm
    have c2 : 4 * gamma * (gamma * (r * r)) = 4 * gamma * gamma * (r * r) := (Int.mul_assoc (4 * gamma) gamma (r * r)).symm
    have c3 : 4 * gamma * (gamma * (s * s)) = 4 * gamma * gamma * (s * s) := (Int.mul_assoc (4 * gamma) gamma (s * s)).symm
    rw [c1, c2, c3]
    omega
  omega
