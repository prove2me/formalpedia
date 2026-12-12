-- Prove2me | solution 1 for CliffordSchurWeyl.thm16_unbalanced_p1_floor
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:31:21.777115+00:00
-- url     : https://prove2.me/submissions/81eb3dfd-76f8-463f-b4ad-51bb348070a4

import Definitions.hex_b0.hex_a9.Def_CliffordSchurWeyl_99ETTD
import Theorems.hex_b2.hex_f8.Thm_CliffordSchurWeyl_mul_cp
import Theorems.hex_86.hex_f4.Thm_CliffordSchurWeyl_mul_sub_sq
import Theorems.hex_56.hex_67.Thm_CliffordSchurWeyl_sq_nonneg

open CliffordSchurWeyl

theorem solution (p q : Int) :
    11 * (q * q) ≤ 25 * (4 * (p * p)) - 60 * (p * q) + 20 * (q * q) ∧ 11 * 8 > 3 * 25 := by
  refine ⟨?_, by decide⟩
  have h1 := mul_sub_sq (10 * p) (3 * q)
  have hsq := sq_nonneg (10 * p - 3 * q)
  have c1 : (10 * p) * (10 * p) = 100 * (p * p) := by rw [mul_cp]; rfl
  have c2 : (10 * p) * (3 * q) = 30 * (p * q) := by rw [mul_cp]; rfl
  have c3 : (3 * q) * (3 * q) = 9 * (q * q) := by rw [mul_cp]; rfl
  rw [c1, c2, c3] at h1; omega
