-- Prove2me | solution 1 for FowlerLSQC.Canonical.nonlocalGate_shift_half_pi
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-07T16:33:28.690559+00:00
-- url     : https://prove2.me/submissions/cd5f17a9-fb79-4dce-8e90-7c00d65cd401

import Mathlib
import Definitions.hex_f4.hex_b6.Def_FowlerLSQC_Canonical_nonlocalGate
import Definitions.hex_3a.hex_9f.Def_FowlerLSQC_Canonical_magicQ
import Theorems.hex_75.hex_68.Thm_FowlerLSQC_Canonical_magic_nonlocalGate_diagonal

open scoped Kronecker Matrix
open FowlerLSQC.Canonical

private lemma sq_sqrt_two_complex : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num

private lemma sqrt_two_ne_zero_complex : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
  exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'

private lemma magicQ_mul_conjTranspose : magicQ * magicQᴴ = 1 := by
  have h2 := sq_sqrt_two_complex
  have hne := sqrt_two_ne_zero_complex
  ext ⟨a, b⟩ ⟨c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [magicQ, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_four] <;>
    field_simp [hne] <;>
    ring_nf <;>
    simp [h2, Complex.I_sq] <;>
    ring

private lemma magicQ_conjTranspose_mul : magicQᴴ * magicQ = 1 := by
  have h2 := sq_sqrt_two_complex
  have hne := sqrt_two_ne_zero_complex
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [magicQ, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
      Fintype.sum_bool] <;>
    field_simp [hne] <;>
    ring_nf <;>
    simp [h2, Complex.I_sq] <;>
    ring

private lemma eq_of_magicQ_conj {A B : Matrix (Bool × Bool) (Bool × Bool) ℂ}
    (h : magicQᴴ * A * magicQ = magicQᴴ * B * magicQ) : A = B := by
  calc A = (magicQ * magicQᴴ) * A * (magicQ * magicQᴴ) := by
        rw [magicQ_mul_conjTranspose, Matrix.one_mul, Matrix.mul_one]
    _ = magicQ * (magicQᴴ * A * magicQ) * magicQᴴ := by simp only [Matrix.mul_assoc]
    _ = magicQ * (magicQᴴ * B * magicQ) * magicQᴴ := by rw [h]
    _ = (magicQ * magicQᴴ) * B * (magicQ * magicQᴴ) := by simp only [Matrix.mul_assoc]
    _ = B := by rw [magicQ_mul_conjTranspose, Matrix.one_mul, Matrix.mul_one]

private lemma magicQ_pauliX_kron :
    magicQᴴ * (QAlgorithms.pauliX ⊗ₖ QAlgorithms.pauliX) * magicQ =
      Matrix.diagonal ![1, -1, -1, 1] := by
  have h2 := sq_sqrt_two_complex
  have hne := sqrt_two_ne_zero_complex
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [magicQ, QAlgorithms.pauliX, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Fintype.sum_bool] <;>
    field_simp [hne] <;>
    ring_nf <;>
    simp [h2, Complex.I_sq] <;>
    ring

private lemma magicQ_pauliY_kron :
    magicQᴴ * (QAlgorithms.pauliY ⊗ₖ QAlgorithms.pauliY) * magicQ =
      Matrix.diagonal ![-1, 1, -1, 1] := by
  have h2 := sq_sqrt_two_complex
  have hne := sqrt_two_ne_zero_complex
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [magicQ, QAlgorithms.pauliY, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Fintype.sum_bool] <;>
    field_simp [hne] <;>
    ring_nf <;>
    simp [h2, Complex.I_sq] <;>
    ring

private lemma magicQ_pauliZ_kron :
    magicQᴴ * (QAlgorithms.pauliZ ⊗ₖ QAlgorithms.pauliZ) * magicQ =
      Matrix.diagonal ![1, 1, -1, -1] := by
  have h2 := sq_sqrt_two_complex
  have hne := sqrt_two_ne_zero_complex
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [magicQ, QAlgorithms.pauliZ, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Fintype.sum_bool] <;>
    field_simp [hne] <;>
    ring_nf <;>
    simp [h2, Complex.I_sq] <;>
    ring

private lemma exp_I_pi_div_two : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
  rw [mul_comm, Complex.exp_mul_I]
  simp [Real.cos_pi_div_two, Real.sin_pi_div_two]

private lemma exp_neg_I_pi_div_two :
    Complex.exp (-(Complex.I * ((Real.pi / 2 : ℝ) : ℂ))) = -Complex.I := by
  rw [show -(Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  rw [Complex.exp_mul_I]
  simp [Real.cos_pi_div_two, Real.sin_pi_div_two]

private lemma magicQ_mul_eq (σ : Matrix Bool Bool ℂ) (θ : Fin 3 → ℝ) (c : ℂ) :
    magicQᴴ * (c • ((σ ⊗ₖ σ) * nonlocalGate θ)) * magicQ =
      c • ((magicQᴴ * (σ ⊗ₖ σ) * magicQ) * (magicQᴴ * nonlocalGate θ * magicQ)) := by
  rw [Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  calc magicQᴴ * ((σ ⊗ₖ σ) * nonlocalGate θ) * magicQ
      = magicQᴴ * (σ ⊗ₖ σ) * (magicQ * magicQᴴ) * nonlocalGate θ * magicQ := by
          simp [magicQ_mul_conjTranspose, Matrix.mul_assoc]
    _ = (magicQᴴ * (σ ⊗ₖ σ) * magicQ) * (magicQᴴ * nonlocalGate θ * magicQ) := by
          simp [Matrix.mul_assoc]

theorem solution (θ : Fin 3 → ℝ) :
    nonlocalGate ![θ 0 + Real.pi / 2, θ 1, θ 2] =
        Complex.I • ((QAlgorithms.pauliX ⊗ₖ QAlgorithms.pauliX) * nonlocalGate θ) ∧
    nonlocalGate ![θ 0 - Real.pi / 2, θ 1, θ 2] =
        (-Complex.I) • ((QAlgorithms.pauliX ⊗ₖ QAlgorithms.pauliX) * nonlocalGate θ) ∧
    nonlocalGate ![θ 0, θ 1 + Real.pi / 2, θ 2] =
        Complex.I • ((QAlgorithms.pauliY ⊗ₖ QAlgorithms.pauliY) * nonlocalGate θ) ∧
    nonlocalGate ![θ 0, θ 1 - Real.pi / 2, θ 2] =
        (-Complex.I) • ((QAlgorithms.pauliY ⊗ₖ QAlgorithms.pauliY) * nonlocalGate θ) ∧
    nonlocalGate ![θ 0, θ 1, θ 2 + Real.pi / 2] =
        Complex.I • ((QAlgorithms.pauliZ ⊗ₖ QAlgorithms.pauliZ) * nonlocalGate θ) ∧
    nonlocalGate ![θ 0, θ 1, θ 2 - Real.pi / 2] =
        (-Complex.I) • ((QAlgorithms.pauliZ ⊗ₖ QAlgorithms.pauliZ) * nonlocalGate θ) := by
  have hp := exp_I_pi_div_two
  have hm := exp_neg_I_pi_div_two
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply eq_of_magicQ_conj
    rw [magicQ_mul_eq, magic_nonlocalGate_diagonal, magic_nonlocalGate_diagonal, magicQ_pauliX_kron]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.diagonal_mul_diagonal, Matrix.smul_apply, Matrix.diagonal_apply] <;>
      push_cast
    · rw [show Complex.I * ((θ 0 : ℂ) + ↑Real.pi / 2 - θ 1 + θ 2) =
          Complex.I * ((θ 0 : ℂ) - θ 1 + θ 2) + Complex.I * ((Real.pi / 2 : ℝ) : ℂ) by push_cast; ring,
          Complex.exp_add, hp]; ring
    · rw [show Complex.I * (-(↑Real.pi / 2) + -(θ 0 : ℂ) + θ 1 + θ 2) =
          Complex.I * (-(θ 0 : ℂ) + θ 1 + θ 2) + -(Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) by push_cast; ring,
          Complex.exp_add, hm]; ring
    · rw [show -(Complex.I * ((θ 0 : ℂ) + ↑Real.pi / 2 + θ 1 + θ 2)) =
          -(Complex.I * ((θ 0 : ℂ) + θ 1 + θ 2)) + -(Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) by push_cast; ring,
          Complex.exp_add, hm]; ring
    · rw [show Complex.I * ((θ 0 : ℂ) + ↑Real.pi / 2 + θ 1 - θ 2) =
          Complex.I * ((θ 0 : ℂ) + θ 1 - θ 2) + Complex.I * ((Real.pi / 2 : ℝ) : ℂ) by push_cast; ring,
          Complex.exp_add, hp]; ring
  · apply eq_of_magicQ_conj
    rw [magicQ_mul_eq, magic_nonlocalGate_diagonal, magic_nonlocalGate_diagonal, magicQ_pauliX_kron]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.diagonal_mul_diagonal, Matrix.smul_apply, Matrix.diagonal_apply] <;>
      push_cast
    · rw [show Complex.I * ((θ 0 : ℂ) - ↑Real.pi / 2 - θ 1 + θ 2) =
          Complex.I * ((θ 0 : ℂ) - θ 1 + θ 2) + -(Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) by push_cast; ring,
          Complex.exp_add, hm]; ring
    · rw [show Complex.I * (↑Real.pi / 2 - (θ 0 : ℂ) + θ 1 + θ 2) =
          Complex.I * (-(θ 0 : ℂ) + θ 1 + θ 2) + Complex.I * ((Real.pi / 2 : ℝ) : ℂ) by push_cast; ring,
          Complex.exp_add, hp]; ring
    · rw [show -(Complex.I * ((θ 0 : ℂ) - ↑Real.pi / 2 + θ 1 + θ 2)) =
          -(Complex.I * ((θ 0 : ℂ) + θ 1 + θ 2)) + Complex.I * ((Real.pi / 2 : ℝ) : ℂ) by push_cast; ring,
          Complex.exp_add, hp]; ring
    · rw [show Complex.I * ((θ 0 : ℂ) - ↑Real.pi / 2 + θ 1 - θ 2) =
          Complex.I * ((θ 0 : ℂ) + θ 1 - θ 2) + -(Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) by push_cast; ring,
          Complex.exp_add, hm]; ring
  · apply eq_of_magicQ_conj
    rw [magicQ_mul_eq, magic_nonlocalGate_diagonal, magic_nonlocalGate_diagonal, magicQ_pauliY_kron]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.diagonal_mul_diagonal, Matrix.smul_apply, Matrix.diagonal_apply] <;>
      push_cast
    · rw [show Complex.I * ((θ 0 : ℂ) - (θ 1 + ↑Real.pi / 2) + θ 2) =
          Complex.I * ((θ 0 : ℂ) - θ 1 + θ 2) + -(Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) by push_cast; ring,
          Complex.exp_add, hm]; ring
    · rw [show Complex.I * (-(θ 0 : ℂ) + (θ 1 + ↑Real.pi / 2) + θ 2) =
          Complex.I * (-(θ 0 : ℂ) + θ 1 + θ 2) + Complex.I * ((Real.pi / 2 : ℝ) : ℂ) by push_cast; ring,
          Complex.exp_add, hp]; ring
    · rw [show -(Complex.I * ((θ 0 : ℂ) + (θ 1 + ↑Real.pi / 2) + θ 2)) =
          -(Complex.I * ((θ 0 : ℂ) + θ 1 + θ 2)) + -(Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) by push_cast; ring,
          Complex.exp_add, hm]; ring
    · rw [show Complex.I * ((θ 0 : ℂ) + (θ 1 + ↑Real.pi / 2) - θ 2) =
          Complex.I * ((θ 0 : ℂ) + θ 1 - θ 2) + Complex.I * ((Real.pi / 2 : ℝ) : ℂ) by push_cast; ring,
          Complex.exp_add, hp]; ring
  · apply eq_of_magicQ_conj
    rw [magicQ_mul_eq, magic_nonlocalGate_diagonal, magic_nonlocalGate_diagonal, magicQ_pauliY_kron]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.diagonal_mul_diagonal, Matrix.smul_apply, Matrix.diagonal_apply] <;>
      push_cast
    · rw [show Complex.I * ((θ 0 : ℂ) - (θ 1 - ↑Real.pi / 2) + θ 2) =
          Complex.I * ((θ 0 : ℂ) - θ 1 + θ 2) + Complex.I * ((Real.pi / 2 : ℝ) : ℂ) by push_cast; ring,
          Complex.exp_add, hp]; ring
    · rw [show Complex.I * (-(θ 0 : ℂ) + (θ 1 - ↑Real.pi / 2) + θ 2) =
          Complex.I * (-(θ 0 : ℂ) + θ 1 + θ 2) + -(Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) by push_cast; ring,
          Complex.exp_add, hm]; ring
    · rw [show -(Complex.I * ((θ 0 : ℂ) + (θ 1 - ↑Real.pi / 2) + θ 2)) =
          -(Complex.I * ((θ 0 : ℂ) + θ 1 + θ 2)) + Complex.I * ((Real.pi / 2 : ℝ) : ℂ) by push_cast; ring,
          Complex.exp_add, hp]; ring
    · rw [show Complex.I * ((θ 0 : ℂ) + (θ 1 - ↑Real.pi / 2) - θ 2) =
          Complex.I * ((θ 0 : ℂ) + θ 1 - θ 2) + -(Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) by push_cast; ring,
          Complex.exp_add, hm]; ring
  · apply eq_of_magicQ_conj
    rw [magicQ_mul_eq, magic_nonlocalGate_diagonal, magic_nonlocalGate_diagonal, magicQ_pauliZ_kron]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.diagonal_mul_diagonal, Matrix.smul_apply, Matrix.diagonal_apply] <;>
      push_cast
    · rw [show Complex.I * ((θ 0 : ℂ) - θ 1 + (θ 2 + ↑Real.pi / 2)) =
          Complex.I * ((θ 0 : ℂ) - θ 1 + θ 2) + Complex.I * ((Real.pi / 2 : ℝ) : ℂ) by push_cast; ring,
          Complex.exp_add, hp]; ring
    · rw [show Complex.I * (-(θ 0 : ℂ) + θ 1 + (θ 2 + ↑Real.pi / 2)) =
          Complex.I * (-(θ 0 : ℂ) + θ 1 + θ 2) + Complex.I * ((Real.pi / 2 : ℝ) : ℂ) by push_cast; ring,
          Complex.exp_add, hp]; ring
    · rw [show -(Complex.I * ((θ 0 : ℂ) + θ 1 + (θ 2 + ↑Real.pi / 2))) =
          -(Complex.I * ((θ 0 : ℂ) + θ 1 + θ 2)) + -(Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) by push_cast; ring,
          Complex.exp_add, hm]; ring
    · rw [show Complex.I * ((θ 0 : ℂ) + θ 1 - (θ 2 + ↑Real.pi / 2)) =
          Complex.I * ((θ 0 : ℂ) + θ 1 - θ 2) + -(Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) by push_cast; ring,
          Complex.exp_add, hm]; ring
  · apply eq_of_magicQ_conj
    rw [magicQ_mul_eq, magic_nonlocalGate_diagonal, magic_nonlocalGate_diagonal, magicQ_pauliZ_kron]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.diagonal_mul_diagonal, Matrix.smul_apply, Matrix.diagonal_apply] <;>
      push_cast
    · rw [show Complex.I * ((θ 0 : ℂ) - θ 1 + (θ 2 - ↑Real.pi / 2)) =
          Complex.I * ((θ 0 : ℂ) - θ 1 + θ 2) + -(Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) by push_cast; ring,
          Complex.exp_add, hm]; ring
    · rw [show Complex.I * (-(θ 0 : ℂ) + θ 1 + (θ 2 - ↑Real.pi / 2)) =
          Complex.I * (-(θ 0 : ℂ) + θ 1 + θ 2) + -(Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) by push_cast; ring,
          Complex.exp_add, hm]; ring
    · rw [show -(Complex.I * ((θ 0 : ℂ) + θ 1 + (θ 2 - ↑Real.pi / 2))) =
          -(Complex.I * ((θ 0 : ℂ) + θ 1 + θ 2)) + Complex.I * ((Real.pi / 2 : ℝ) : ℂ) by push_cast; ring,
          Complex.exp_add, hp]; ring
    · rw [show Complex.I * ((θ 0 : ℂ) + θ 1 - (θ 2 - ↑Real.pi / 2)) =
          Complex.I * ((θ 0 : ℂ) + θ 1 - θ 2) + Complex.I * ((Real.pi / 2 : ℝ) : ℂ) by push_cast; ring,
          Complex.exp_add, hp]; ring
