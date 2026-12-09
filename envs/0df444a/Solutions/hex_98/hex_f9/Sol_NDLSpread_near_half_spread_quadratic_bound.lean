-- Prove2me | solution 1 for NDLSpread.near_half_spread_quadratic_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T14:16:16.332113+00:00
-- url     : https://prove2.me/submissions/5d177341-f7fe-4fde-9cf2-ac23a0001ceb

import Definitions.hex_93.hex_38.Def_NDLSpreadAndKyFanCore_931ARP
import Theorems.hex_4b.hex_80.Thm_NDLSpread_sq_nonneg_int

open NDLSpread

theorem solution (M eps : Int) :
    M * M - (M - 2 * eps) * (M - 2 * eps) = 4 * M * eps - 4 * (eps * eps) ∧
      M * M - (M - 2 * eps) * (M - 2 * eps) ≤ 4 * M * eps := by
  have hsq : (M - 2 * eps) * (M - 2 * eps) = M * M - 4 * M * eps + 4 * (eps * eps) := by
    have a1 : (M - 2 * eps) * (M - 2 * eps) =
        M * M - M * (2 * eps) - (2 * eps) * M + (2 * eps) * (2 * eps) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
    have a2 : M * (2 * eps) = 2 * M * eps := by
      rw [← Int.mul_assoc M 2 eps, Int.mul_comm M 2]
    have a3 : (2 * eps) * M = 2 * M * eps := by
      rw [Int.mul_comm (2 * eps) M, a2]
    have a4 : (2 * eps) * (2 * eps) = 4 * (eps * eps) := by
      rw [Int.mul_assoc 2 eps (2 * eps), Int.mul_left_comm eps 2 eps, ← Int.mul_assoc 2 2 (eps * eps)]; rfl
    have a5 : 4 * M * eps = 2 * M * eps + 2 * M * eps := by
      have h4 : (4 : Int) = 2 + 2 := rfl
      rw [h4, Int.add_mul, Int.add_mul]
    rw [a1, a2, a3, a4, a5]
    omega
  have hnn : 0 ≤ eps * eps := sq_nonneg_int eps
  constructor
  · omega
  · omega
