-- Prove2me | solution 1 for CliffordSchurWeyl.thm14_unbalanced_extreme_branches
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:30:48.237535+00:00
-- url     : https://prove2.me/submissions/b4809d5c-2b9a-429f-8025-9b16fd224087

import Definitions.hex_b0.hex_a9.Def_CliffordSchurWeyl_99ETTD
import Theorems.hex_b2.hex_f8.Thm_CliffordSchurWeyl_mul_cp
import Theorems.hex_86.hex_f4.Thm_CliffordSchurWeyl_mul_sub_sq
import Theorems.hex_56.hex_67.Thm_CliffordSchurWeyl_sq_nonneg

open CliffordSchurWeyl

theorem solution (p q : Int) :
    (25 * (25 * (p * p) - 16 * (p * q) + 4 * (q * q)) ≥ 36 * (q * q)) ∧
    (5 * (10 * (p * p) - 8 * (p * q) + 2 * (q * q)) ≥ 2 * (q * q)) ∧
    (53 * (53 * (p * p) - 48 * (p * q) + 12 * (q * q)) ≥ 60 * (q * q)) ∧
    (12 * 8 > 3 * 25 ∧ 2 * 8 > 3 * 5 ∧ 20 * 8 > 3 * 53) := by
  refine ⟨?_, ?_, ?_, by decide⟩
  · have h1 := mul_sub_sq (25 * p) (8 * q)
    have hsq := sq_nonneg (25 * p - 8 * q)
    have c1 : (25 * p) * (25 * p) = 625 * (p * p) := by rw [mul_cp]; rfl
    have c2 : (25 * p) * (8 * q) = 200 * (p * q) := by rw [mul_cp]; rfl
    have c3 : (8 * q) * (8 * q) = 64 * (q * q) := by rw [mul_cp]; rfl
    rw [c1, c2, c3] at h1; omega
  · have h1 := mul_sub_sq (5 * p) (2 * q)
    have hsq := sq_nonneg (5 * p - 2 * q)
    have c1 : (5 * p) * (5 * p) = 25 * (p * p) := by rw [mul_cp]; rfl
    have c2 : (5 * p) * (2 * q) = 10 * (p * q) := by rw [mul_cp]; rfl
    have c3 : (2 * q) * (2 * q) = 4 * (q * q) := by rw [mul_cp]; rfl
    rw [c1, c2, c3] at h1; omega
  · have h1 := mul_sub_sq (53 * p) (24 * q)
    have hsq := sq_nonneg (53 * p - 24 * q)
    have c1 : (53 * p) * (53 * p) = 2809 * (p * p) := by rw [mul_cp]; rfl
    have c2 : (53 * p) * (24 * q) = 1272 * (p * q) := by rw [mul_cp]; rfl
    have c3 : (24 * q) * (24 * q) = 576 * (q * q) := by rw [mul_cp]; rfl
    rw [c1, c2, c3] at h1; omega
