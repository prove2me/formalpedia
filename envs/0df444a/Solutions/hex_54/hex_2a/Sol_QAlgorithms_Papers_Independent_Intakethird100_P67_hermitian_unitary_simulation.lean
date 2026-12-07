-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P67.hermitian_unitary_simulation
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-07T14:18:11.423785+00:00
-- url     : https://prove2.me/submissions/e685d9ea-6d40-4d6d-ae70-8c2d737fca2f

import Definitions.hex_c6.hex_01.Def_QAlgorithms_Papers_Independent_Intakethird100_P67

noncomputable section

open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator

attribute [local instance] Classical.propDecidable

open MeasureTheory Filter

open QAlgorithms QAlgorithms.Papers.Independent.Intakethird100.P67

theorem exp_involution_aux {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ)
    (hM : M * M = 1) (θ : ℝ) :
    NormedSpace.exp ((Complex.I * θ) • M) =
      (Complex.cos θ) • (1 : Matrix ι ι ℂ) + (Complex.I * Complex.sin θ) • M := by
  have hpow : ∀ n : ℕ, M ^ (2 * n) = 1 := fun n => by rw [pow_mul, sq, hM, one_pow]
  have h := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) ((Complex.I * θ) • M)
  refine h.unique ?_
  refine HasSum.even_add_odd ?_ ?_
  · have hc := (Complex.hasSum_cos' (θ : ℂ)).smul_const (1 : Matrix ι ι ℂ)
    refine hc.congr_fun fun n => ?_
    rw [smul_pow, hpow, smul_smul, mul_comm Complex.I, div_eq_inv_mul]
  · have hs := ((Complex.hasSum_sin' (θ : ℂ)).mul_left Complex.I).smul_const M
    refine hs.congr_fun fun n => ?_
    rw [smul_pow, pow_succ M, hpow, one_mul, smul_smul, mul_comm Complex.I (θ : ℂ)]
    congr 1
    field_simp

theorem solution {I : Type*} [Fintype I] [DecidableEq I] (V : Matrix.unitaryGroup I ℂ)
    (hV : (V : Matrix I I ℂ).IsHermitian) (theta : ℝ) (psi : EuclideanSpace ℂ I)
    (hpsi : IsState psi) :
    systemControlled (V : Matrix I I ℂ) * Matrix.kronecker (1 : Matrix I I ℂ) (positivePhaseEvolution pauliX theta) *
      systemControlled (V : Matrix I I ℂ) = positivePhaseEvolution (Matrix.kronecker (V : Matrix I I ℂ) pauliX) theta ∧
    act (systemControlled (V : Matrix I I ℂ) * Matrix.kronecker (1 : Matrix I I ℂ) (positivePhaseEvolution pauliX theta) *
      systemControlled (V : Matrix I I ℂ)) (tensorVec psi (act hadamard (ket false))) =
      tensorVec (act (positivePhaseEvolution (V : Matrix I I ℂ) theta) psi) (act hadamard (ket false)) := by
  set U : Matrix I I ℂ := (V : Matrix I I ℂ) with hUdef
  have hUU : U * U = 1 := by
    have h1 := Matrix.mem_unitaryGroup_iff.mp V.2
    have h2 : star U = U := hV
    rw [← hUdef, h2] at h1
    exact h1
  have hX : pauliX * pauliX = 1 := by
    ext a b; cases a <;> cases b <;> simp [pauliX, Matrix.mul_apply]
  have hCC : systemControlled U * systemControlled U = 1 := by
    ext ⟨i, a⟩ ⟨j, b⟩
    cases a <;> cases b <;>
      simp [systemControlled, QAlgorithms.controlled, Matrix.mul_apply, Fintype.sum_prod_type,
        Matrix.one_apply]
    rw [← Matrix.mul_apply, hUU, Matrix.one_apply]
  have hCXC : systemControlled U * Matrix.kronecker (1 : Matrix I I ℂ) pauliX *
      systemControlled U = Matrix.kronecker U pauliX := by
    ext ⟨i, a⟩ ⟨j, b⟩
    cases a <;> cases b <;>
      simp [systemControlled, QAlgorithms.controlled, Matrix.mul_apply, Fintype.sum_prod_type,
        Matrix.one_apply, pauliX, Matrix.kronecker, Matrix.kroneckerMap_apply]
  have hVX : Matrix.kronecker U pauliX * Matrix.kronecker U pauliX = 1 := by
    simp only [Matrix.kronecker]
    rw [← Matrix.mul_kronecker_mul, hUU, hX, Matrix.one_kronecker_one]
  have part1 : systemControlled U * Matrix.kronecker (1 : Matrix I I ℂ) (positivePhaseEvolution pauliX theta) *
      systemControlled U = positivePhaseEvolution (Matrix.kronecker U pauliX) theta := by
    unfold positivePhaseEvolution
    rw [exp_involution_aux _ hX, exp_involution_aux _ hVX]
    simp only [Matrix.kronecker] at hCXC ⊢
    rw [Matrix.kronecker_add,
      Matrix.kronecker_smul, Matrix.kronecker_smul, Matrix.one_kronecker_one, ← hCXC]
    simp only [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, hCC, mul_assoc]
  refine ⟨part1, ?_⟩
  rw [part1]
  unfold positivePhaseEvolution
  rw [exp_involution_aux _ hVX, exp_involution_aux _ hUU]
  have hh : ∀ b, act hadamard (ket false) b = ((Real.sqrt 2)⁻¹ : ℂ) := by
    intro b
    cases b <;> simp [act, hadamard, ket]
  ext ⟨i, b⟩
  simp [act, tensorVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec, dotProduct,
    Fintype.sum_prod_type, Matrix.kronecker, Matrix.kroneckerMap_apply, pauliX]
  cases b <;> simp only [hadamard, ket] <;> simp [Finset.mul_sum, Finset.sum_mul, add_mul] <;>
    exact congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun x _ => by ring)
