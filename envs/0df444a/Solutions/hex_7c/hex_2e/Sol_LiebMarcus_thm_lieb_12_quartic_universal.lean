-- Prove2me | solution 1 for LiebMarcus.thm_lieb_12_quartic_universal
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:43:18.823388+00:00
-- url     : https://prove2.me/submissions/c44e9cbb-71cd-4baf-b6b3-72132877099b

import Definitions.hex_49.hex_20.Def_LiebMarcusStability_8MTBCX
import Theorems.hex_fc.hex_00.Thm_LiebMarcus_int_sq_nonneg
import Theorems.hex_23.hex_bd.Thm_LiebMarcus_triple_re_bound_12

open LiebMarcus LiebMarcus.GInt LiebMarcus.EInt LiebMarcus.S2Int

theorem solution (D : Int) (b1 b2 c : GInt)
    (hD : 0 ≤ D)
    (hb1 : b1.normSq ≤ D * D) (hb2 : b2.normSq ≤ D * D)
    (hdet : 0 ≤ D * (D * D - c.normSq) - D * (b1.normSq + b2.normSq) +
        2 * (GInt.mul (GInt.mul (GInt.conj b1) b2) c).re) :
    let s := b1.normSq + b2.normSq
    let R := 2 * (GInt.mul (GInt.mul (GInt.conj b1) b2) c).re
    let X := D * s + R
    s * s ≤ D * X := by
  intro s R X
  have hs0 : 0 ≤ s := by
    dsimp only [s, GInt.normSq]
    have := int_sq_nonneg b1.re; have := int_sq_nonneg b1.im
    have := int_sq_nonneg b2.re; have := int_sq_nonneg b2.im
    omega
  have hs_le : s ≤ 2 * (D * D) := by dsimp only [s]; omega
  by_cases hcase : 2 * D * s ≤ X
  · have h1 : D * (2 * D * s) ≤ D * X := Int.mul_le_mul_of_nonneg_left hcase hD
    have h2 : s * s ≤ 2 * (D * D) * s := Int.mul_le_mul_of_nonneg_right hs_le hs0
    have h3 : D * (2 * D * s) = 2 * (D * D) * s := by
      rw [← Int.mul_assoc D (2 * D) s, Int.mul_left_comm D 2 D]
    omega
  · have h2Ds : 2 * D * s = 2 * (D * s) := Int.mul_assoc 2 D s
    have hpos : 0 < 2 * D * s - X := by omega
    have hR2 : R * R ≤ s * s * c.normSq := triple_re_bound_12 b1 b2 c
    have hR_eq : X - D * s = R := by dsimp only [X]; omega
    have hsq_step : s * s * (D * D - c.normSq) ≤ X * (2 * D * s - X) := by
      have hexp : s * s * (D * D) - X * (2 * D * s - X) = R * R := by
        rw [← hR_eq, Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub]
        have a1 : s * s * (D * D) = D * s * (D * s) := by
          rw [Int.mul_assoc D s (D * s), ← Int.mul_assoc s D s, Int.mul_comm s D,
              Int.mul_assoc D s s, ← Int.mul_assoc D D (s * s), Int.mul_comm (D * D) (s * s)]
        have a2 : X * (2 * D * s) = X * (D * s) + D * s * X := by
          have e : 2 * D * s = D * s + D * s := by omega
          rw [e, Int.mul_add, Int.mul_comm X (D * s)]
        omega
      have hd : s * s * (D * D - c.normSq) = s * s * (D * D) - s * s * c.normSq :=
        Int.mul_sub _ _ _
      omega
    have hdet' : 2 * D * s - X ≤ D * (D * D - c.normSq) := by
      have h1 : D * (b1.normSq + b2.normSq) = D * s := rfl
      have h2 : 2 * (GInt.mul (GInt.mul (GInt.conj b1) b2) c).re = R := rfl
      have h3 : X = D * s + R := rfl
      omega
    have hmul1 : s * s * (2 * D * s - X) ≤ s * s * (D * (D * D - c.normSq)) :=
      Int.mul_le_mul_of_nonneg_left hdet' (int_sq_nonneg s)
    have hmul2 : D * (s * s * (D * D - c.normSq)) ≤ D * (X * (2 * D * s - X)) :=
      Int.mul_le_mul_of_nonneg_left hsq_step hD
    have hcomm : s * s * (D * (D * D - c.normSq)) = D * (s * s * (D * D - c.normSq)) := by
      rw [Int.mul_left_comm (s * s) D (D * D - c.normSq)]
    have hassocR : D * (X * (2 * D * s - X)) = D * X * (2 * D * s - X) :=
      (Int.mul_assoc D X (2 * D * s - X)).symm
    have hcomb : s * s * (2 * D * s - X) ≤ D * X * (2 * D * s - X) := by
      omega
    have hdiff : 0 ≤ (D * X - s * s) * (2 * D * s - X) := by
      rw [Int.sub_mul]
      omega
    by_cases hlt : D * X < s * s
    · have hprod_neg : 0 < (s * s - D * X) * (2 * D * s - X) :=
        Int.mul_pos (by omega) hpos
      have hflip : (s * s - D * X) * (2 * D * s - X) = -((D * X - s * s) * (2 * D * s - X)) := by
        rw [Int.sub_mul, Int.sub_mul]; omega
      omega
    · omega
