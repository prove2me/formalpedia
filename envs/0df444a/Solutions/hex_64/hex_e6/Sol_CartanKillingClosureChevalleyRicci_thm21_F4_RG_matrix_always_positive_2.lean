-- Prove2me | solution 2 for CartanKillingClosureChevalleyRicci.thm21_F4_RG_matrix_always_positive
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:11:06.288817+00:00
-- url     : https://prove2.me/submissions/49ca7101-5f96-4324-bb44-7857765d0946

import Definitions.hex_be.hex_df.Def_CartanKillingClosureChevalleyRicci_8J6A8S
import Theorems.hex_10.hex_33.Thm_CartanKillingClosureChevalleyRicci_pow_pos_int

open CartanKillingClosureChevalleyRicci CartanKillingClosureChevalleyRicci.Mat2 CartanKillingClosureChevalleyRicci.Mat3

theorem solution (a b : Int) (ha : 0 < a) (hb : 0 < b) :
    let M := mat_F4_RG a b
    let D := (a ^ 2 + 4 * b ^ 2) * (3 * a ^ 2 + 4 * b ^ 2)
    M.tr = 108 * (a ^ 6) + 795 * (a ^ 5 * b) + 1260 * (a ^ 4 * b ^ 2) + 5004 * (a ^ 3 * b ^ 3)
        + 2308 * (a ^ 2 * b ^ 4) + 5760 * (a * b ^ 5) + 592 * (b ^ 6) ∧
    M.det = 12 * D * b * a * (9 * (a ^ 6) + 3474 * (a ^ 5 * b) + 4173 * (a ^ 4 * b ^ 2)
        + 23112 * (a ^ 3 * b ^ 3) + 16580 * (a ^ 2 * b ^ 4) + 27648 * (a * b ^ 5) + 14208 * (b ^ 6)) ∧
    0 < M.tr ∧ 0 < M.det := by
  intro M D
  have ha2 : 0 < a ^ 2 := pow_pos_int ha 2
  have ha3 : 0 < a ^ 3 := pow_pos_int ha 3
  have ha4 : 0 < a ^ 4 := pow_pos_int ha 4
  have ha5 : 0 < a ^ 5 := pow_pos_int ha 5
  have ha6 : 0 < a ^ 6 := pow_pos_int ha 6
  have hb2 : 0 < b ^ 2 := pow_pos_int hb 2
  have hb3 : 0 < b ^ 3 := pow_pos_int hb 3
  have hb4 : 0 < b ^ 4 := pow_pos_int hb 4
  have hb5 : 0 < b ^ 5 := pow_pos_int hb 5
  have hb6 : 0 < b ^ 6 := pow_pos_int hb 6
  have h51 : 0 < a ^ 5 * b := Int.mul_pos ha5 hb
  have h42 : 0 < a ^ 4 * b ^ 2 := Int.mul_pos ha4 hb2
  have h33 : 0 < a ^ 3 * b ^ 3 := Int.mul_pos ha3 hb3
  have h24 : 0 < a ^ 2 * b ^ 4 := Int.mul_pos ha2 hb4
  have h15 : 0 < a * b ^ 5 := Int.mul_pos ha hb5
  have hD : 0 < D := Int.mul_pos (by omega) (by omega)
  have et : M.tr = 108 * (a ^ 6) + 795 * (a ^ 5 * b) + 1260 * (a ^ 4 * b ^ 2) + 5004 * (a ^ 3 * b ^ 3)
      + 2308 * (a ^ 2 * b ^ 4) + 5760 * (a * b ^ 5) + 592 * (b ^ 6) := by
    simp only [M, mat_F4_RG, Mat2.tr]; grind
  have ed : M.det = 12 * D * b * a * (9 * (a ^ 6) + 3474 * (a ^ 5 * b) + 4173 * (a ^ 4 * b ^ 2)
      + 23112 * (a ^ 3 * b ^ 3) + 16580 * (a ^ 2 * b ^ 4) + 27648 * (a * b ^ 5) + 14208 * (b ^ 6)) := by
    simp only [M, mat_F4_RG, Mat2.det, D]; grind
  have htr : 0 < M.tr := by rw [et]; omega
  have hinner : 0 < 9 * (a ^ 6) + 3474 * (a ^ 5 * b) + 4173 * (a ^ 4 * b ^ 2)
      + 23112 * (a ^ 3 * b ^ 3) + 16580 * (a ^ 2 * b ^ 4) + 27648 * (a * b ^ 5) + 14208 * (b ^ 6) := by omega
  have hdet : 0 < M.det := by
    rw [ed]
    exact Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.mul_pos (by decide) hD) hb) ha) hinner
  exact ⟨et, ed, htr, hdet⟩
