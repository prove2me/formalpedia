-- Prove2me | solution 1 for CartanKillingClosureChevalleyRicci.thm01_Cn_Qp_matrix_sylvester
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T05:18:54.16581+00:00
-- url     : https://prove2.me/submissions/9d2c2d68-9f12-4b0a-96da-af125f1327f7

import Definitions.hex_be.hex_df.Def_CartanKillingClosureChevalleyRicci_8J6A8S
import Theorems.hex_63.hex_3e.Thm_CartanKillingClosureChevalleyRicci_horner_pos

open CartanKillingClosureChevalleyRicci CartanKillingClosureChevalleyRicci.Mat2 CartanKillingClosureChevalleyRicci.Mat3

theorem solution (n : Int) (hn : 3 ≤ n) :
    let m := n - 3
    let D := n * (n - 1) * (n + 1)
    let M := mat_Cn_Qp n
    M.a12 = M.a21 ∧ M.a13 = M.a31 ∧ M.a23 = M.a32 ∧
    0 < D ∧
    M.minor1 = 3 * ((((4 * m + 47) * m + 201) * m + 368) * m + 241) ∧
    M.minor2 = 3 * D * (((((88 * m + 1182) * m + 6137) * m + 15299) * m + 18180) * m + 8158) ∧
    M.minor3 = 36 * D * D * (((((((88 * m + 1478) * m + 10427) * m + 40090) * m + 90539) * m
        + 119599) * m + 85072) * m + 24959) ∧
    0 < M.minor1 ∧ 0 < M.minor2 ∧ 0 < M.minor3 := by
  intro m D M
  have hm : 0 ≤ m := by omega
  have hD : 0 < D := Int.mul_pos (Int.mul_pos (by omega) (by omega)) (by omega)
  have e1 : M.minor1 = 3 * ((((4 * m + 47) * m + 201) * m + 368) * m + 241) := by
    simp only [M, mat_Cn_Qp, Mat3.minor1]; grind
  have e2 : M.minor2 = 3 * D * (((((88 * m + 1182) * m + 6137) * m + 15299) * m + 18180) * m + 8158) := by
    simp only [M, mat_Cn_Qp, Mat3.minor2, D]; grind
  have e3 : M.minor3 = 36 * D * D * (((((((88 * m + 1478) * m + 10427) * m + 40090) * m + 90539) * m
      + 119599) * m + 85072) * m + 24959) := by
    simp only [M, mat_Cn_Qp, Mat3.minor3, D]; grind
  have hp1 : 0 < ((((4 * m + 47) * m + 201) * m + 368) * m + 241) :=
    horner_pos hm (horner_pos hm (horner_pos hm (horner_pos hm (by decide) (by decide)) (by decide)) (by decide)) (by decide)
  have hp2 : 0 < (((((88 * m + 1182) * m + 6137) * m + 15299) * m + 18180) * m + 8158) :=
    horner_pos hm (horner_pos hm (horner_pos hm (horner_pos hm (horner_pos hm (by decide) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)
  have hp3 : 0 < (((((((88 * m + 1478) * m + 10427) * m + 40090) * m + 90539) * m
      + 119599) * m + 85072) * m + 24959) :=
    horner_pos hm (horner_pos hm (horner_pos hm (horner_pos hm (horner_pos hm (horner_pos hm (horner_pos hm (by decide) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)
  refine ⟨rfl, rfl, rfl, hD, e1, e2, e3, ?_, ?_, ?_⟩
  · rw [e1]; exact Int.mul_pos (by decide) hp1
  · rw [e2]; exact Int.mul_pos (Int.mul_pos (by decide) hD) hp2
  · rw [e3]; exact Int.mul_pos (Int.mul_pos (Int.mul_pos (by decide) hD) hD) hp3
