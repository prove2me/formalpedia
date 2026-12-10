-- Prove2me | solution 2 for YmActionUniversality.riccati_discriminant_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:51:20.576585+00:00
-- url     : https://prove2.me/submissions/816859e8-75bc-4078-b0c1-b17ad2d9d929

import Definitions.hex_4d.hex_a2.Def_ActionUniversalityCerts_9JHSCH
import Theorems.hex_77.hex_8c.Thm_YmActionUniversality_add_assoc_pure
import Theorems.hex_34.hex_05.Thm_YmActionUniversality_add_mul_pure
import Theorems.hex_78.hex_07.Thm_YmActionUniversality_mul_add_pure
import Theorems.hex_45.hex_a4.Thm_YmActionUniversality_mul_assoc_pure
import Theorems.hex_25.hex_5b.Thm_YmActionUniversality_mul_comm_pure
import Theorems.hex_eb.hex_6d.Thm_YmActionUniversality_mul_one_pure
import Theorems.hex_56.hex_5b.Thm_YmActionUniversality_one_mul_pure

open YmActionUniversality

theorem solution (n : Nat) :
    (2 * n + 1) * (2 * n + 3) + 1 = 4 * (n + 1) * (n + 1) := by
  have hL : (2 * n + 1) * (2 * n + 3) = 4 * (n * n) + 8 * n + 3 := by
    rw [add_mul_pure, mul_add_pure, mul_add_pure]
    have e1 : (2 * n) * (2 * n) = 4 * (n * n) := by
      rw [mul_assoc_pure 2 n (2 * n), mul_comm_pure n (2 * n)]
      rw [mul_assoc_pure 2 n n, ← mul_assoc_pure 2 2 (n * n)]
    have e2 : (2 * n) * 3 + 1 * (2 * n) = 8 * n := by
      rw [mul_comm_pure (2 * n) 3, ← mul_assoc_pure 3 2 n, one_mul_pure, ← add_mul_pure 6 2 n]
    have e3 : 1 * 3 = 3 := rfl
    rw [e1, e3]
    rw [add_assoc_pure (4 * (n * n)) ((2 * n) * 3) (1 * (2 * n) + 3)]
    rw [← add_assoc_pure ((2 * n) * 3) (1 * (2 * n)) 3]
    rw [e2, ← add_assoc_pure]
  have hR : 4 * (n + 1) * (n + 1) = 4 * (n * n) + 8 * n + 4 := by
    rw [mul_add_pure 4 n 1, add_mul_pure (4 * n) (4 * 1) (n + 1)]
    rw [mul_add_pure (4 * n) n 1, mul_add_pure (4 * 1) n 1]
    have f1 : 4 * n * n = 4 * (n * n) := mul_assoc_pure 4 n n
    have f2 : 4 * n * 1 + 4 * 1 * n = 8 * n := by
      rw [mul_one_pure (4 * n), mul_one_pure 4, ← add_mul_pure 4 4 n]
    have f3 : 4 * 1 * 1 = 4 := rfl
    rw [f1, f3]
    rw [add_assoc_pure (4 * (n * n)) (4 * n * 1) (4 * 1 * n + 4)]
    rw [← add_assoc_pure (4 * n * 1) (4 * 1 * n) 4]
    rw [f2, ← add_assoc_pure]
  rw [hL, hR, add_assoc_pure]
