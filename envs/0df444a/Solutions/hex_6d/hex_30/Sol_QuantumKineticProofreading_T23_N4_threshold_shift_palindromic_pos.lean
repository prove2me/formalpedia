-- Prove2me | solution 1 for QuantumKineticProofreading.T23_N4_threshold_shift_palindromic_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T08:41:29.566588+00:00
-- url     : https://prove2.me/submissions/4e10e66f-17a1-472e-b987-08d2bd762b8a

import Definitions.hex_0e.hex_4a.Def_QuantumKineticProofreading_9X98SA
import Theorems.hex_03.hex_de.Thm_QuantumKineticProofreading_int_mul_pos
import Theorems.hex_f8.hex_f5.Thm_QuantumKineticProofreading_mul_cub_quart2
import Theorems.hex_7c.hex_d3.Thm_QuantumKineticProofreading_mul_lin2
import Theorems.hex_78.hex_21.Thm_QuantumKineticProofreading_mul_quad_lin2
import Theorems.hex_c8.hex_d7.Thm_QuantumKineticProofreading_mul_quad_quad2

open QuantumKineticProofreading

theorem solution (p q : Int) (hp : 0 < p) (hq : p < q) :
    (p + 4 * q) * (3 * p + q) * (3 * p + 4 * q) * (p * p + 8 * p * q + 4 * q * q) *
      (70 * p * p + 70 * p * q + 9 * q * q) <
    (p + 3 * q) * (4 * p + q) * (4 * p + 3 * q) * (4 * p * p + 8 * p * q + q * q) *
      (9 * p * p + 70 * p * q + 70 * q * q) := by
  have hid :
      (p + 3 * q) * (4 * p + q) * (4 * p + 3 * q) * (4 * p * p + 8 * p * q + q * q) *
        (9 * p * p + 70 * p * q + 70 * q * q) -
      (p + 4 * q) * (3 * p + q) * (3 * p + 4 * q) * (p * p + 8 * p * q + 4 * q * q) *
        (70 * p * p + 70 * p * q + 9 * q * q) =
      (q - p) * (
        54 * (p * p * p * p * p * p) +
        1358 * (p * p * p * p * p * q) +
        7661 * (p * p * p * p * q * q) +
        12876 * (p * p * p * q * q * q) +
        7661 * (p * p * q * q * q * q) +
        1358 * (p * q * q * q * q * q) +
        54 * (q * q * q * q * q * q)) := by
    have hL1a : (1 * p + 3 * q) * (4 * p + 1 * q) = 4 * (p * p) + 13 * (p * q) + 3 * (q * q) := by
      rw [mul_lin2]; rfl
    have hL1 : (p + 3 * q) * (4 * p + q) * (4 * p + 3 * q) =
        16 * (p * p * p) + 64 * (p * p * q) + 51 * (p * q * q) + 9 * (q * q * q) := by
      have e1 : p + 3 * q = 1 * p + 3 * q := by omega
      have e2 : 4 * p + q = 4 * p + 1 * q := by omega
      rw [e1, e2, hL1a, mul_quad_lin2]; rfl
    have hL2 : (4 * p * p + 8 * p * q + q * q) * (9 * p * p + 70 * p * q + 70 * q * q) =
        36 * (p * p * p * p) + 352 * (p * p * p * q) + 849 * (p * p * q * q) + 630 * (p * q * q * q) + 70 * (q * q * q * q) := by
      have e1 : 4 * p * p + 8 * p * q + q * q = 4 * (p * p) + 8 * (p * q) + 1 * (q * q) := by
        simp only [Int.mul_assoc, Int.one_mul]
      have e2 : 9 * p * p + 70 * p * q + 70 * q * q = 9 * (p * p) + 70 * (p * q) + 70 * (q * q) := by
        simp only [Int.mul_assoc]
      rw [e1, e2, mul_quad_quad2]; rfl
    have hR1a : (1 * p + 4 * q) * (3 * p + 1 * q) = 3 * (p * p) + 13 * (p * q) + 4 * (q * q) := by
      rw [mul_lin2]; rfl
    have hR1 : (p + 4 * q) * (3 * p + q) * (3 * p + 4 * q) =
        9 * (p * p * p) + 51 * (p * p * q) + 64 * (p * q * q) + 16 * (q * q * q) := by
      have e1 : p + 4 * q = 1 * p + 4 * q := by omega
      have e2 : 3 * p + q = 3 * p + 1 * q := by omega
      rw [e1, e2, hR1a, mul_quad_lin2]; rfl
    have hR2 : (p * p + 8 * p * q + 4 * q * q) * (70 * p * p + 70 * p * q + 9 * q * q) =
        70 * (p * p * p * p) + 630 * (p * p * p * q) + 849 * (p * p * q * q) + 352 * (p * q * q * q) + 36 * (q * q * q * q) := by
      have e1 : p * p + 8 * p * q + 4 * q * q = 1 * (p * p) + 8 * (p * q) + 4 * (q * q) := by
        simp only [Int.mul_assoc, Int.one_mul]
      have e2 : 70 * p * p + 70 * p * q + 9 * q * q = 70 * (p * p) + 70 * (p * q) + 9 * (q * q) := by
        simp only [Int.mul_assoc]
      rw [e1, e2, mul_quad_quad2]; rfl
    have hL : (p + 3 * q) * (4 * p + q) * (4 * p + 3 * q) * (4 * p * p + 8 * p * q + q * q) *
        (9 * p * p + 70 * p * q + 70 * q * q) =
        ((p + 3 * q) * (4 * p + q) * (4 * p + 3 * q)) *
        ((4 * p * p + 8 * p * q + q * q) * (9 * p * p + 70 * p * q + 70 * q * q)) := by
      rw [Int.mul_assoc]
    have hR : (p + 4 * q) * (3 * p + q) * (3 * p + 4 * q) * (p * p + 8 * p * q + 4 * q * q) *
        (70 * p * p + 70 * p * q + 9 * q * q) =
        ((p + 4 * q) * (3 * p + q) * (3 * p + 4 * q)) *
        ((p * p + 8 * p * q + 4 * q * q) * (70 * p * p + 70 * p * q + 9 * q * q)) := by
      rw [Int.mul_assoc]
    rw [hL, hR, hL1, hL2, hR1, hR2, mul_cub_quart2, mul_cub_quart2]
    have hRHS :
      (q - p) * (
        54 * (p * p * p * p * p * p) +
        1358 * (p * p * p * p * p * q) +
        7661 * (p * p * p * p * q * q) +
        12876 * (p * p * p * q * q * q) +
        7661 * (p * p * q * q * q * q) +
        1358 * (p * q * q * q * q * q) +
        54 * (q * q * q * q * q * q)) =
      (-54) * (p * p * p * p * p * p * p) +
      (-1304) * (p * p * p * p * p * p * q) +
      (-6303) * (p * p * p * p * p * q * q) +
      (-5215) * (p * p * p * p * q * q * q) +
      5215 * (p * p * p * q * q * q * q) +
      6303 * (p * p * q * q * q * q * q) +
      1304 * (p * q * q * q * q * q * q) +
      54 * (q * q * q * q * q * q * q) := by
      have c0 : q * (54 * (p * p * p * p * p * p)) = 54 * (p * p * p * p * p * p * q) := by
        rw [Int.mul_left_comm, Int.mul_comm q]
      have c1 : q * (1358 * (p * p * p * p * p * q)) = 1358 * (p * p * p * p * p * q * q) := by
        simp only [Int.mul_assoc, Int.mul_left_comm]
      have c2 : q * (7661 * (p * p * p * p * q * q)) = 7661 * (p * p * p * p * q * q * q) := by
        simp only [Int.mul_assoc, Int.mul_left_comm]
      have c3 : q * (12876 * (p * p * p * q * q * q)) = 12876 * (p * p * p * q * q * q * q) := by
        simp only [Int.mul_assoc, Int.mul_left_comm]
      have c4 : q * (7661 * (p * p * q * q * q * q)) = 7661 * (p * p * q * q * q * q * q) := by
        simp only [Int.mul_assoc, Int.mul_left_comm]
      have c5 : q * (1358 * (p * q * q * q * q * q)) = 1358 * (p * q * q * q * q * q * q) := by
        simp only [Int.mul_assoc, Int.mul_left_comm]
      have c6 : q * (54 * (q * q * q * q * q * q)) = 54 * (q * q * q * q * q * q * q) := by
        simp only [Int.mul_assoc, Int.mul_left_comm]
      have d0 : p * (54 * (p * p * p * p * p * p)) = 54 * (p * p * p * p * p * p * p) := by simp only [Int.mul_assoc, Int.mul_left_comm]
      have d1 : p * (1358 * (p * p * p * p * p * q)) = 1358 * (p * p * p * p * p * p * q) := by simp only [Int.mul_assoc, Int.mul_left_comm]
      have d2 : p * (7661 * (p * p * p * p * q * q)) = 7661 * (p * p * p * p * p * q * q) := by simp only [Int.mul_assoc, Int.mul_left_comm]
      have d3 : p * (12876 * (p * p * p * q * q * q)) = 12876 * (p * p * p * p * q * q * q) := by simp only [Int.mul_assoc, Int.mul_left_comm]
      have d4 : p * (7661 * (p * p * q * q * q * q)) = 7661 * (p * p * p * q * q * q * q) := by simp only [Int.mul_assoc, Int.mul_left_comm]
      have d5 : p * (1358 * (p * q * q * q * q * q)) = 1358 * (p * p * q * q * q * q * q) := by simp only [Int.mul_assoc, Int.mul_left_comm]
      have d6 : p * (54 * (q * q * q * q * q * q)) = 54 * (p * q * q * q * q * q * q) := by simp only [Int.mul_assoc, Int.mul_left_comm]
      rw [Int.sub_mul]
      simp only [Int.mul_add, c0, c1, c2, c3, c4, c5, c6, d0, d1, d2, d3, d4, d5, d6]
      omega
    rw [hRHS]
    omega
  have hqpos : 0 < q := by omega
  have hqp : 0 < q - p := by omega
  have hp2 : 0 < p * p := int_mul_pos hp hp
  have hq2 : 0 < q * q := int_mul_pos hqpos hqpos
  have hp3 : 0 < p * p * p := int_mul_pos hp2 hp
  have hq3 : 0 < q * q * q := int_mul_pos hq2 hqpos
  have hp4 : 0 < p * p * p * p := int_mul_pos hp3 hp
  have hq4 : 0 < q * q * q * q := int_mul_pos hq3 hqpos
  have hp5 : 0 < p * p * p * p * p := int_mul_pos hp4 hp
  have hq5 : 0 < q * q * q * q * q := int_mul_pos hq4 hqpos
  have t0 : 0 < 54 * (p * p * p * p * p * p) := int_mul_pos (by omega) (int_mul_pos hp5 hp)
  have t1 : 0 < 1358 * (p * p * p * p * p * q) := int_mul_pos (by omega) (int_mul_pos hp5 hqpos)
  have t2 : 0 < 7661 * (p * p * p * p * q * q) := int_mul_pos (by omega) (int_mul_pos (int_mul_pos hp4 hqpos) hqpos)
  have t3 : 0 < 12876 * (p * p * p * q * q * q) := int_mul_pos (by omega) (int_mul_pos (int_mul_pos (int_mul_pos hp3 hqpos) hqpos) hqpos)
  have t4 : 0 < 7661 * (p * p * q * q * q * q) := int_mul_pos (by omega) (int_mul_pos (int_mul_pos (int_mul_pos (int_mul_pos hp2 hqpos) hqpos) hqpos) hqpos)
  have t5 : 0 < 1358 * (p * q * q * q * q * q) := int_mul_pos (by omega) (int_mul_pos (int_mul_pos (int_mul_pos (int_mul_pos (int_mul_pos hp hqpos) hqpos) hqpos) hqpos) hqpos)
  have t6 : 0 < 54 * (q * q * q * q * q * q) := int_mul_pos (by omega) (int_mul_pos hq5 hqpos)
  have hsum : 0 < 54 * (p * p * p * p * p * p) + 1358 * (p * p * p * p * p * q) +
      7661 * (p * p * p * p * q * q) + 12876 * (p * p * p * q * q * q) +
      7661 * (p * p * q * q * q * q) + 1358 * (p * q * q * q * q * q) +
      54 * (q * q * q * q * q * q) := by omega
  have hpos := int_mul_pos hqp hsum
  omega
