-- Prove2me | solution 1 for Newton.su2_bracket_31
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-25T00:48:50.196048+00:00
-- url     : https://prove2.me/submissions/f4ab3439-3a5f-4d4b-bce5-0f36646480e5

import Definitions.hex_5b.hex_3c.Def_Newton_Gauge_LieAlgebra
import Definitions.hex_27.hex_1d.Def_Newton_Gauge_GellMannMatrices
import Theorems.hex_20.hex_4e.Thm_Newton_SuNAlgebra_lie_def
import Theorems.hex_5d.hex_f1.Thm_Newton_SuNAlgebra_lie_matrix
attribute [local simp] Newton.SuNAlgebra.lie_matrix


section
open Matrix
namespace Newton
private theorem fin2_eq_zero_or_one (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp
private theorem pauliZ_mul_pauliX_00 : (pauliZ * pauliX) 0 0 = 0 := by
  rw [Matrix.mul_apply]; simp only [pauliX, pauliZ, Fin.sum_univ_two, Fin.isValue,
             cons_val_zero, cons_val_one]; ring
private theorem pauliZ_mul_pauliX_01 : (pauliZ * pauliX) 0 1 = 1 := by
  rw [Matrix.mul_apply]; simp only [pauliX, pauliZ, Fin.sum_univ_two, Fin.isValue,
             cons_val_zero, cons_val_one]; ring
private theorem pauliZ_mul_pauliX_10 : (pauliZ * pauliX) 1 0 = -1 := by
  rw [Matrix.mul_apply]; simp only [pauliX, pauliZ, Fin.sum_univ_two, Fin.isValue,
             cons_val_zero, cons_val_one]; ring
private theorem pauliZ_mul_pauliX_11 : (pauliZ * pauliX) 1 1 = 0 := by
  rw [Matrix.mul_apply]; simp only [pauliX, pauliZ, Fin.sum_univ_two, Fin.isValue,
             cons_val_zero, cons_val_one]; ring
private theorem pauliX_mul_pauliZ_00 : (pauliX * pauliZ) 0 0 = 0 := by
  rw [Matrix.mul_apply]; simp only [pauliX, pauliZ, Fin.sum_univ_two, Fin.isValue,
             cons_val_zero, cons_val_one]; ring
private theorem pauliX_mul_pauliZ_01 : (pauliX * pauliZ) 0 1 = -1 := by
  rw [Matrix.mul_apply]; simp only [pauliX, pauliZ, Fin.sum_univ_two, Fin.isValue,
             cons_val_zero, cons_val_one]; ring
private theorem pauliX_mul_pauliZ_10 : (pauliX * pauliZ) 1 0 = 1 := by
  rw [Matrix.mul_apply]; simp only [pauliX, pauliZ, Fin.sum_univ_two, Fin.isValue,
             cons_val_zero, cons_val_one]; ring
private theorem pauliX_mul_pauliZ_11 : (pauliX * pauliZ) 1 1 = 0 := by
  rw [Matrix.mul_apply]; simp only [pauliX, pauliZ, Fin.sum_univ_two, Fin.isValue,
             cons_val_zero, cons_val_one]; ring
private theorem pauliZX_comm_00 :
    (pauliZ * pauliX - pauliX * pauliZ) 0 0 = ((2 * Complex.I) • pauliY) 0 0 := by
  rw [Matrix.sub_apply, Matrix.smul_apply]; simp only [pauliY, smul_eq_mul,
             cons_val_zero, pauliZ_mul_pauliX_00, pauliX_mul_pauliZ_00]; ring
private theorem pauliZX_comm_01 :
    (pauliZ * pauliX - pauliX * pauliZ) 0 1 = ((2 * Complex.I) • pauliY) 0 1 := by
  rw [Matrix.sub_apply, Matrix.smul_apply]; simp only [pauliY, smul_eq_mul,
             cons_val_zero, cons_val_one,
             pauliZ_mul_pauliX_01, pauliX_mul_pauliZ_01]
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  ring_nf; rw [hI2]; ring
private theorem pauliZX_comm_10 :
    (pauliZ * pauliX - pauliX * pauliZ) 1 0 = ((2 * Complex.I) • pauliY) 1 0 := by
  rw [Matrix.sub_apply, Matrix.smul_apply]; simp only [pauliY, smul_eq_mul,
             cons_val_zero, cons_val_one,
             pauliZ_mul_pauliX_10, pauliX_mul_pauliZ_10]
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  ring_nf; rw [hI2]; ring
private theorem pauliZX_comm_11 :
    (pauliZ * pauliX - pauliX * pauliZ) 1 1 = ((2 * Complex.I) • pauliY) 1 1 := by
  rw [Matrix.sub_apply, Matrix.smul_apply]; simp only [pauliY, smul_eq_mul,
             cons_val_zero, cons_val_one,
             pauliZ_mul_pauliX_11, pauliX_mul_pauliZ_11]; ring
private theorem pauliZ_pauliX_commutator :
    pauliZ * pauliX - pauliX * pauliZ = (2 * Complex.I) • pauliY := by
  ext i j
  rcases fin2_eq_zero_or_one i with hi | hi <;>
  rcases fin2_eq_zero_or_one j with hj | hj <;>
  simp only [hi, hj, pauliZX_comm_00, pauliZX_comm_01, pauliZX_comm_10, pauliZX_comm_11]
end Newton
end

set_option autoImplicit false
open Matrix
open Newton
namespace Newton
theorem _root_.solution : ⁅su2Gen3, su2Gen1⁆ = su2Gen2 := by
  apply SuNAlgebra.ext
  simp only [SuNAlgebra.lie_def, su2Gen1, su2Gen2, su2Gen3,
             su2Gen1Matrix, su2Gen2Matrix, su2Gen3Matrix]
  have h1 : (-Complex.I / 2 : ℂ) • pauliZ * ((-Complex.I / 2 : ℂ) • pauliX) =
      ((-Complex.I / 2) * (-Complex.I / 2)) • (pauliZ * pauliX) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have h2 : (-Complex.I / 2 : ℂ) • pauliX * ((-Complex.I / 2 : ℂ) • pauliZ) =
      ((-Complex.I / 2) * (-Complex.I / 2)) • (pauliX * pauliZ) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [h1, h2, ← smul_sub, pauliZ_pauliX_commutator, smul_smul]
  have hcoef : (-Complex.I / 2) * (-Complex.I / 2) * (2 * Complex.I) = -Complex.I / 2 := by
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, hI2]; ring
    ring_nf; rw [hI3]; ring
  rw [hcoef]
end Newton
