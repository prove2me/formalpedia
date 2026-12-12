-- Prove2me | solution 1 for LiebMarcus.thm_marcus3_universal
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:44:30.590052+00:00
-- url     : https://prove2.me/submissions/7f878e9d-b7fe-47c1-a9ff-b73a028e4f2b

import Definitions.hex_49.hex_20.Def_LiebMarcusStability_8MTBCX
import Theorems.hex_ab.hex_30.Thm_LiebMarcus_amgm_cubic_int
import Theorems.hex_2c.hex_b3.Thm_LiebMarcus_gint_normSq_mul
import Theorems.hex_97.hex_f8.Thm_LiebMarcus_gint_re_sq_le_normSq
import Theorems.hex_11.hex_e7.Thm_LiebMarcus_int_le_of_sq_le
import Theorems.hex_fc.hex_00.Thm_LiebMarcus_int_sq_nonneg

open LiebMarcus LiebMarcus.GInt LiebMarcus.EInt LiebMarcus.S2Int

theorem solution (D : Int) (a b c : GInt)
    (hD : 0 ≤ D)
    (hdet : 0 ≤ D * D * D - D * (a.normSq + b.normSq + c.normSq) +
        2 * (GInt.mul (GInt.mul a (GInt.conj b)) c).re) :
    let r := a.normSq + b.normSq + c.normSq
    let R := 2 * (GInt.mul (GInt.mul a (GInt.conj b)) c).re
    2 * D * r ≤ 3 * (D * r + R) := by
  intro r R
  have ha0 : 0 ≤ a.normSq := by
    simp only [GInt.normSq]; have := int_sq_nonneg a.re; have := int_sq_nonneg a.im; omega
  have hb0 : 0 ≤ b.normSq := by
    simp only [GInt.normSq]; have := int_sq_nonneg b.re; have := int_sq_nonneg b.im; omega
  have hc0 : 0 ≤ c.normSq := by
    simp only [GInt.normSq]; have := int_sq_nonneg c.re; have := int_sq_nonneg c.im; omega
  have hr0 : 0 ≤ r := by dsimp only [r]; omega
  have hDR : 2 * D * r = 2 * (D * r) := Int.mul_assoc 2 D r
  have hDr_def : D * (a.normSq + b.normSq + c.normSq) = D * r := rfl
  have hR_def : 2 * (GInt.mul (GInt.mul a (GInt.conj b)) c).re = R := rfl
  by_cases hreg : 3 * (D * D) ≤ 4 * r
  · have hmul : D * (3 * (D * D)) ≤ D * (4 * r) := Int.mul_le_mul_of_nonneg_left hreg hD
    have hL : D * (3 * (D * D)) = 3 * (D * D * D) := by
      rw [Int.mul_left_comm D 3 (D * D), ← Int.mul_assoc D D D]
    have hR : D * (4 * r) = 4 * (D * r) := Int.mul_left_comm D 4 r
    omega
  · have hsmall : 4 * r ≤ 3 * (D * D) := by omega
    by_cases hR0 : 0 ≤ R
    · have hDr0 : 0 ≤ D * r := Int.mul_nonneg hD hr0
      omega
    · let z := GInt.mul (GInt.mul a (GInt.conj b)) c
      have hz1 : z.re * z.re ≤ z.normSq := gint_re_sq_le_normSq z
      have hz2 : z.normSq = a.normSq * b.normSq * c.normSq := by
        dsimp only [z]
        rw [gint_normSq_mul, gint_normSq_mul]
        have hcb : (GInt.conj b).normSq = b.normSq := by simp [GInt.conj, GInt.normSq, Int.neg_mul_neg]
        rw [hcb]
      have hamgm : 27 * a.normSq * b.normSq * c.normSq ≤ r * r * r :=
        amgm_cubic_int a.normSq b.normSq c.normSq ha0 hb0 hc0
      have hRsq : R * R = 4 * (z.re * z.re) := by
        dsimp only [R]
        rw [Int.mul_assoc 2 z.re (2 * z.re), Int.mul_left_comm z.re 2 z.re, ← Int.mul_assoc 2 2]
        rfl
      have h27R : 27 * (R * R) ≤ 4 * (r * r * r) := by
        have hstep1 : 27 * (R * R) ≤ 108 * z.normSq := by rw [hRsq]; omega
        rw [hz2] at hstep1
        have hstep2 : 108 * (a.normSq * b.normSq * c.normSq) =
            4 * (27 * a.normSq * b.normSq * c.normSq) := by
          have : 27 * a.normSq * b.normSq * c.normSq = 27 * (a.normSq * b.normSq * c.normSq) := by
            rw [Int.mul_assoc 27 a.normSq b.normSq, Int.mul_assoc 27 (a.normSq * b.normSq) c.normSq]
          rw [this, ← Int.mul_assoc 4 27]
          rfl
        omega
      have hcub : 4 * (r * r * r) ≤ 3 * (D * D) * (r * r) := by
        have hm := Int.mul_le_mul_of_nonneg_right hsmall (int_sq_nonneg r)
        have hL : 4 * r * (r * r) = 4 * (r * r * r) := by
          rw [Int.mul_assoc 4 r (r * r), ← Int.mul_assoc r r r]
        omega
      have hsq_final : (-(3 * R)) * (-(3 * R)) ≤ (D * r) * (D * r) := by
        have hL : (-(3 * R)) * (-(3 * R)) = 9 * (R * R) := by
          rw [Int.neg_mul_neg, Int.mul_assoc 3 R (3 * R), Int.mul_left_comm R 3 R, ← Int.mul_assoc 3 3]
          rfl
        have hR' : (D * r) * (D * r) = D * D * (r * r) := by
          rw [Int.mul_assoc D r (D * r), ← Int.mul_assoc r D r, Int.mul_comm r D,
              Int.mul_assoc D r r, ← Int.mul_assoc D D (r * r)]
        have h3 : 3 * (D * D * (r * r)) = 3 * (D * D) * (r * r) := (Int.mul_assoc 3 (D * D) (r * r)).symm
        omega
      have hDr0 : 0 ≤ D * r := Int.mul_nonneg hD hr0
      have hneg3R : -(3 * R) ≤ D * r := int_le_of_sq_le (-(3 * R)) (D * r) (by omega) hDr0 hsq_final
      omega
