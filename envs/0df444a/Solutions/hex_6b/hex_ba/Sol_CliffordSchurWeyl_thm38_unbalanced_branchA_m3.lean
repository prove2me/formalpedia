-- Prove2me | solution 1 for CliffordSchurWeyl.thm38_unbalanced_branchA_m3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:36:57.197859+00:00
-- url     : https://prove2.me/submissions/021c6123-bfd2-4215-a0aa-b9d994996fee

import Definitions.hex_b0.hex_a9.Def_CliffordSchurWeyl_99ETTD
import Theorems.hex_c2.hex_82.Thm_CliffordSchurWeyl_mul_add_sq
import Theorems.hex_b2.hex_f8.Thm_CliffordSchurWeyl_mul_cp
import Theorems.hex_86.hex_f4.Thm_CliffordSchurWeyl_mul_sub_sq
import Theorems.hex_56.hex_67.Thm_CliffordSchurWeyl_sq_nonneg

open CliffordSchurWeyl

theorem solution (p T q : Int) (hTp : T ≤ p) (hq : 0 ≤ q) :
    3180 * (q * q) ≤ 2809 * (3 * (p * p) + 2 * (T * T) + 12 * ((q - p - T) * (q - p - T))) ∧
    3180 * 8 > 3 * (3 * 2809) := by
  refine ⟨?_, by decide⟩
  have hid :
      2809 * (3 * (p * p) + 2 * (T * T) + 12 * ((q - p - T) * (q - p - T))) =
      3180 * (q * q) + 1272 * (q * (p - T)) +
      3 * ((53 * p - 24 * q) * (53 * p - 24 * q)) +
      2 * ((53 * T - 24 * q) * (53 * T - 24 * q)) +
      12 * ((53 * p + 53 * T - 48 * q) * (53 * p + 53 * T - 48 * q)) := by
    have hqpt : (q - p - T) * (q - p - T) =
        q * q + p * p + T * T - 2 * (p * q) - 2 * (T * q) + 2 * (p * T) := by
      rw [mul_sub_sq (q - p) T, mul_sub_sq q p]
      simp only [Int.sub_mul, Int.mul_sub]
      have c1 : q * p = p * q := Int.mul_comm _ _
      have c2 : q * T = T * q := Int.mul_comm _ _
      rw [c1, c2]; omega
    have h1 : (53 * p - 24 * q) * (53 * p - 24 * q) =
        2809 * (p * p) - 2544 * (p * q) + 576 * (q * q) := by
      rw [mul_sub_sq (53 * p) (24 * q)]
      have a1 : (53 * p) * (53 * p) = 2809 * (p * p) := by rw [mul_cp]; rfl
      have a2 : (53 * p) * (24 * q) = 1272 * (p * q) := by rw [mul_cp]; rfl
      have a3 : (24 * q) * (24 * q) = 576 * (q * q) := by rw [mul_cp]; rfl
      rw [a1, a2, a3]; omega
    have h2 : (53 * T - 24 * q) * (53 * T - 24 * q) =
        2809 * (T * T) - 2544 * (T * q) + 576 * (q * q) := by
      rw [mul_sub_sq (53 * T) (24 * q)]
      have a1 : (53 * T) * (53 * T) = 2809 * (T * T) := by rw [mul_cp]; rfl
      have a2 : (53 * T) * (24 * q) = 1272 * (T * q) := by rw [mul_cp]; rfl
      have a3 : (24 * q) * (24 * q) = 576 * (q * q) := by rw [mul_cp]; rfl
      rw [a1, a2, a3]; omega
    have h3 : (53 * p + 53 * T - 48 * q) * (53 * p + 53 * T - 48 * q) =
        2809 * (p * p) + 2809 * (T * T) + 2304 * (q * q) + 5618 * (p * T) -
        5088 * (p * q) - 5088 * (T * q) := by
      rw [mul_sub_sq (53 * p + 53 * T) (48 * q), mul_add_sq (53 * p) (53 * T)]
      simp only [Int.add_mul, Int.mul_add]
      have a1 : (53 * p) * (53 * p) = 2809 * (p * p) := by rw [mul_cp]; rfl
      have a2 : (53 * p) * (53 * T) = 2809 * (p * T) := by rw [mul_cp]; rfl
      have a3 : (53 * T) * (53 * T) = 2809 * (T * T) := by rw [mul_cp]; rfl
      have a4 : (53 * p) * (48 * q) = 2544 * (p * q) := by rw [mul_cp]; rfl
      have a5 : (53 * T) * (48 * q) = 2544 * (T * q) := by rw [mul_cp]; rfl
      have a6 : (48 * q) * (48 * q) = 2304 * (q * q) := by rw [mul_cp]; rfl
      rw [a1, a2, a3, a4, a5, a6]; omega
    have h4 : q * (p - T) = p * q - T * q := by
      rw [Int.mul_sub]
      have c1 : q * p = p * q := Int.mul_comm _ _
      have c2 : q * T = T * q := Int.mul_comm _ _
      rw [c1, c2]
    rw [hqpt, h1, h2, h3, h4]; omega
  have hp1 : 0 ≤ q * (p - T) := Int.mul_nonneg hq (by omega)
  have hs1 := sq_nonneg (53 * p - 24 * q)
  have hs2 := sq_nonneg (53 * T - 24 * q)
  have hs3 := sq_nonneg (53 * p + 53 * T - 48 * q)
  omega
