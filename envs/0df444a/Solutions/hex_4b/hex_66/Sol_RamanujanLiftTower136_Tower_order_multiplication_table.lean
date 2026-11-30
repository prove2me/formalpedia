-- Prove2me | solution 1 for RamanujanLiftTower136.Tower.order_multiplication_table
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T16:39:25.024878+00:00
-- url     : https://prove2.me/submissions/73781448-b8e5-4c4a-b77c-31f571705949

import Definitions.hex_0d.hex_4f.Def_RamanujanLiftTower136_Tower_Arithmetic

namespace RamanujanLiftTower136.Tower.MT136
open RamanujanLiftTower136.Tower QuadraticAlgebra

lemma inv2_F : (2 : F)⁻¹ = ⟨1/2, 0⟩ := inv_eq_of_mul_eq_one_right (by ext <;> simp)
lemma inv6_F : (6 : F)⁻¹ = ⟨1/6, 0⟩ := inv_eq_of_mul_eq_one_right (by ext <;> simp <;> norm_num)
lemma half_F : (1 / 2 : F) = ⟨1/2, 0⟩ := by rw [one_div, inv2_F]
lemma sixth_F : (1 / 6 : F) = ⟨1/6, 0⟩ := by rw [one_div, inv6_F]

theorem t_ii : qi * qi = -1 := by
  try simp only [qu, qv, half_F, sixth_F]
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
  · simp [qi, qj, qk, scalar, inv2_F, inv6_F, QuaternionAlgebra.re_ofNat, QuaternionAlgebra.imI_ofNat,
      QuaternionAlgebra.imJ_ofNat, QuaternionAlgebra.imK_ofNat, QuaternionAlgebra.re_mul,
      QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul]
    first | done | (ext <;> simp [r] <;> norm_num) | norm_num
theorem t_uu : qu * qu = qu - 1 := by
  try simp only [qu, qv, half_F, sixth_F]
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
  · simp [qi, qj, qk, scalar, inv2_F, inv6_F, QuaternionAlgebra.re_ofNat, QuaternionAlgebra.imI_ofNat,
      QuaternionAlgebra.imJ_ofNat, QuaternionAlgebra.imK_ofNat, QuaternionAlgebra.re_mul,
      QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul]
    first | done | (ext <;> simp [r] <;> norm_num) | norm_num
theorem t_vv : qv * qv = -6 - scalar r * qv := by
  try simp only [qu, qv, half_F, sixth_F]
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
  · simp [qi, qj, qk, scalar, inv2_F, inv6_F, QuaternionAlgebra.re_ofNat, QuaternionAlgebra.imI_ofNat,
      QuaternionAlgebra.imJ_ofNat, QuaternionAlgebra.imK_ofNat, QuaternionAlgebra.re_mul,
      QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul]
    first | done | (ext <;> simp [r] <;> norm_num) | norm_num
theorem t_iu : qi * qu = scalar (2 * r) - qi - scalar r * qu + 3 * qv := by
  try simp only [qu, qv, half_F, sixth_F]
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
  · simp [qi, qj, qk, scalar, inv2_F, inv6_F, QuaternionAlgebra.re_ofNat, QuaternionAlgebra.imI_ofNat,
      QuaternionAlgebra.imJ_ofNat, QuaternionAlgebra.imK_ofNat, QuaternionAlgebra.re_mul,
      QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul]
    first | done | (ext <;> simp [r] <;> norm_num) | norm_num
theorem t_ui : qu * qi = -scalar (2 * r) + 2 * qi + scalar r * qu - 3 * qv := by
  try simp only [qu, qv, half_F, sixth_F]
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
  · simp [qi, qj, qk, scalar, inv2_F, inv6_F, QuaternionAlgebra.re_ofNat, QuaternionAlgebra.imI_ofNat,
      QuaternionAlgebra.imJ_ofNat, QuaternionAlgebra.imK_ofNat, QuaternionAlgebra.re_mul,
      QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul]
    first | done | (ext <;> simp [r] <;> norm_num) | norm_num
theorem t_iv : qi * qv = 11 - scalar r * qi - 6 * qu + scalar r * qv := by
  try simp only [qu, qv, half_F, sixth_F]
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
  · simp [qi, qj, qk, scalar, inv2_F, inv6_F, QuaternionAlgebra.re_ofNat, QuaternionAlgebra.imI_ofNat,
      QuaternionAlgebra.imJ_ofNat, QuaternionAlgebra.imK_ofNat, QuaternionAlgebra.re_mul,
      QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul]
    first | done | (ext <;> simp [r] <;> norm_num) | norm_num
theorem t_vi : qv * qi = -12 + 6 * qu - scalar r * qv := by
  try simp only [qu, qv, half_F, sixth_F]
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
  · simp [qi, qj, qk, scalar, inv2_F, inv6_F, QuaternionAlgebra.re_ofNat, QuaternionAlgebra.imI_ofNat,
      QuaternionAlgebra.imJ_ofNat, QuaternionAlgebra.imK_ofNat, QuaternionAlgebra.re_mul,
      QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul]
    first | done | (ext <;> simp [r] <;> norm_num) | norm_num
theorem t_uv : qu * qv = -scalar r + qi - qv := by
  try simp only [qu, qv, half_F, sixth_F]
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
  · simp [qi, qj, qk, scalar, inv2_F, inv6_F, QuaternionAlgebra.re_ofNat, QuaternionAlgebra.imI_ofNat,
      QuaternionAlgebra.imJ_ofNat, QuaternionAlgebra.imK_ofNat, QuaternionAlgebra.re_mul,
      QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul]
    first | done | (ext <;> simp [r] <;> norm_num) | norm_num
theorem t_vu : qv * qu = scalar r - qi - scalar r * qu + 2 * qv := by
  try simp only [qu, qv, half_F, sixth_F]
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
  · simp [qi, qj, qk, scalar, inv2_F, inv6_F, QuaternionAlgebra.re_ofNat, QuaternionAlgebra.imI_ofNat,
      QuaternionAlgebra.imJ_ofNat, QuaternionAlgebra.imK_ofNat, QuaternionAlgebra.re_mul,
      QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul]
    first | done | (ext <;> simp [r] <;> norm_num) | norm_num

theorem trace_pairing :
    Matrix.of (fun s t => trd (orderBasis s * orderBasis t)) =
      !![2, 0, 1, -r; 0, -2, 0, -1; 1, 0, -1, -r; -r, -1, -r, 5] := by
  refine Matrix.ext fun s t => ?_
  fin_cases s <;> fin_cases t <;>
  · simp only [orderBasis, qu, qv, half_F, sixth_F, Matrix.of_apply]
    simp [trd, inv2_F, inv6_F, qi, qj, qk, scalar, QuaternionAlgebra.re_mul]
    first | done | (ext <;> simp [r] <;> norm_num) | norm_num

theorem r_sq : r * r = 17 := by ext <;> simp [r]

theorem trace_det : Matrix.det (!![2, 0, 1, -r; 0, -2, 0, -1; 1, 0, -1, -r; -r, -1, -r, 5] :
    Matrix (Fin 4) (Fin 4) F) = -1 := by
  have h1 : Fin.succAbove (2 : Fin 4) (2 : Fin 3) = 3 := by decide
  have h2 : Fin.succAbove (3 : Fin 4) (2 : Fin 3) = 2 := by decide
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.submatrix, h1, h2]
  linear_combination (-2 : F) * r_sq

end RamanujanLiftTower136.Tower.MT136

open RamanujanLiftTower136.Tower in
theorem solution :
    qi * qi = -1 ∧ qu * qu = qu - 1 ∧ qv * qv = -6 - scalar r * qv ∧
    qi * qu = scalar (2 * r) - qi - scalar r * qu + 3 * qv ∧
    qu * qi = -scalar (2 * r) + 2 * qi + scalar r * qu - 3 * qv ∧
    qi * qv = 11 - scalar r * qi - 6 * qu + scalar r * qv ∧
    qv * qi = -12 + 6 * qu - scalar r * qv ∧
    qu * qv = -scalar r + qi - qv ∧
    qv * qu = scalar r - qi - scalar r * qu + 2 * qv ∧
    Matrix.of (fun s t => trd (orderBasis s * orderBasis t)) =
      !![2, 0, 1, -r; 0, -2, 0, -1; 1, 0, -1, -r; -r, -1, -r, 5] ∧
    Matrix.det (!![2, 0, 1, -r; 0, -2, 0, -1; 1, 0, -1, -r; -r, -1, -r, 5] :
      Matrix (Fin 4) (Fin 4) F) = -1 := by
  open RamanujanLiftTower136.Tower.MT136 in
  exact ⟨t_ii, t_uu, t_vv, t_iu, t_ui, t_iv, t_vi, t_uv, t_vu, trace_pairing, trace_det⟩
