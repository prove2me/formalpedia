-- Prove2me | solution 1 for FowlerLSQC.Canonical.magic_nonlocalGate_diagonal
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T11:34:03.508655+00:00
-- url     : https://prove2.me/submissions/f2e2e9b8-dfff-4b3f-b85a-bea6f677f1ef

import Mathlib
import Definitions.hex_3a.hex_9f.Def_FowlerLSQC_Canonical_magicQ
import Definitions.hex_f4.hex_b6.Def_FowlerLSQC_Canonical_nonlocalGate
open scoped Matrix Kronecker

open FowlerLSQC.Canonical in
theorem fowler_magicQ_unitary :
    magicQ * magicQᴴ = 1 ∧ magicQᴴ * magicQ = 1 := by
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow]; simp
  have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    intro h; rw [h] at h2; norm_num at h2
  constructor
  · ext ⟨a, b⟩ ⟨c, d⟩
    cases a <;> cases b <;> cases c <;> cases d <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, magicQ, Matrix.conjTranspose_apply] <;>
      field_simp <;> ring_nf <;> simp only [h2, Complex.I_sq] <;> norm_num
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fintype.sum_prod_type, magicQ, Matrix.conjTranspose_apply] <;>
      field_simp <;> ring_nf <;> simp only [h2, Complex.I_sq] <;> norm_num

open FowlerLSQC.Canonical in
theorem fowler_conj_XX :
    magicQᴴ * (QAlgorithms.pauliX ⊗ₖ QAlgorithms.pauliX) * magicQ = Matrix.diagonal ![1, -1, -1, 1] := by
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow]; simp
  have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    intro h; rw [h] at h2; norm_num at h2
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, magicQ, Matrix.conjTranspose_apply,
      Matrix.kroneckerMap_apply, QAlgorithms.pauliX, ] <;>
    field_simp <;> ring_nf <;> simp only [h2, Complex.I_sq] <;> norm_num

open FowlerLSQC.Canonical in
theorem fowler_conj_YY :
    magicQᴴ * (QAlgorithms.pauliY ⊗ₖ QAlgorithms.pauliY) * magicQ = Matrix.diagonal ![-1, 1, -1, 1] := by
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow]; simp
  have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    intro h; rw [h] at h2; norm_num at h2
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, magicQ, Matrix.conjTranspose_apply,
      Matrix.kroneckerMap_apply, QAlgorithms.pauliY, ] <;>
    field_simp <;> ring_nf <;> simp only [h2, Complex.I_sq] <;> norm_num

open FowlerLSQC.Canonical in
theorem fowler_conj_ZZ :
    magicQᴴ * (QAlgorithms.pauliZ ⊗ₖ QAlgorithms.pauliZ) * magicQ = Matrix.diagonal ![1, 1, -1, -1] := by
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow]; simp
  have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    intro h; rw [h] at h2; norm_num at h2
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, magicQ, Matrix.conjTranspose_apply,
      Matrix.kroneckerMap_apply, QAlgorithms.pauliZ, ] <;>
    field_simp <;> ring_nf <;> simp only [h2, Complex.I_sq] <;> norm_num

open FowlerLSQC.Canonical in
theorem fowler_conj_A (θ : Fin 3 → ℝ) :
    magicQᴴ * (Complex.I •
    ((θ 0 : ℂ) • (QAlgorithms.pauliX ⊗ₖ QAlgorithms.pauliX) +
      (θ 1 : ℂ) • (QAlgorithms.pauliY ⊗ₖ QAlgorithms.pauliY) +
      (θ 2 : ℂ) • (QAlgorithms.pauliZ ⊗ₖ QAlgorithms.pauliZ))) * magicQ =
      Matrix.diagonal ![Complex.I * ((θ 0 : ℂ) - θ 1 + θ 2),
        Complex.I * (-(θ 0 : ℂ) + θ 1 + θ 2),
        -(Complex.I * ((θ 0 : ℂ) + θ 1 + θ 2)),
        Complex.I * ((θ 0 : ℂ) + θ 1 - θ 2)] := by
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, fowler_conj_XX, fowler_conj_YY,
    fowler_conj_ZZ]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

open FowlerLSQC.Canonical in
theorem solution (θ : Fin 3 → ℝ) :
    magicQᴴ * nonlocalGate θ * magicQ =
      Matrix.diagonal ![Complex.exp (Complex.I * ((θ 0 : ℂ) - θ 1 + θ 2)),
        Complex.exp (Complex.I * (-(θ 0 : ℂ) + θ 1 + θ 2)),
        Complex.exp (-(Complex.I * ((θ 0 : ℂ) + θ 1 + θ 2))),
        Complex.exp (Complex.I * ((θ 0 : ℂ) + θ 1 - θ 2))] := by
  obtain ⟨h1, h2⟩ := fowler_magicQ_unitary
  let _ : NormedRing (Matrix (Bool × Bool) (Bool × Bool) ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix (Bool × Bool) (Bool × Bool) ℂ) := Matrix.linftyOpNormedAlgebra
  let _ : NormedAlgebra ℚ (Matrix (Bool × Bool) (Bool × Bool) ℂ) := Matrix.linftyOpNormedAlgebra
  have _ : CompleteSpace (Matrix (Bool × Bool) (Bool × Bool) ℂ) := FiniteDimensional.complete ℂ _
  let _ : NormedRing (Matrix (Fin 4) (Fin 4) ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℚ (Matrix (Fin 4) (Fin 4) ℂ) := Matrix.linftyOpNormedAlgebra
  let f : Matrix (Bool × Bool) (Bool × Bool) ℂ →+* Matrix (Fin 4) (Fin 4) ℂ :=
    { toFun := fun X => magicQᴴ * X * magicQ
      map_one' := by simp [h2]
      map_mul' := fun X Y => by
        calc magicQᴴ * (X * Y) * magicQ
            = magicQᴴ * X * (magicQ * magicQᴴ) * Y * magicQ := by
              rw [h1]; simp [Matrix.mul_assoc]
          _ = _ := by simp [Matrix.mul_assoc]
      map_zero' := by simp
      map_add' := fun X Y => by simp [Matrix.mul_add, Matrix.add_mul] }
  have hc : Continuous f :=
    (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
  have key := NormedSpace.map_exp f hc (Complex.I •
    ((θ 0 : ℂ) • (QAlgorithms.pauliX ⊗ₖ QAlgorithms.pauliX) +
      (θ 1 : ℂ) • (QAlgorithms.pauliY ⊗ₖ QAlgorithms.pauliY) +
      (θ 2 : ℂ) • (QAlgorithms.pauliZ ⊗ₖ QAlgorithms.pauliZ)))
  have hA : f (Complex.I •
    ((θ 0 : ℂ) • (QAlgorithms.pauliX ⊗ₖ QAlgorithms.pauliX) +
      (θ 1 : ℂ) • (QAlgorithms.pauliY ⊗ₖ QAlgorithms.pauliY) +
      (θ 2 : ℂ) • (QAlgorithms.pauliZ ⊗ₖ QAlgorithms.pauliZ))) = _ := fowler_conj_A θ
  rw [hA] at key
  refine key.trans ((Matrix.exp_diagonal _).trans ?_)
  congr 1
  ext k
  fin_cases k <;> simp [Complex.exp_eq_exp_ℂ]
