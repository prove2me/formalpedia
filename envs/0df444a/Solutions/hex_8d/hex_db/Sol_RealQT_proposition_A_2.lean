-- Prove2me | solution 1 for RealQT.proposition_A_2
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:14:20.537051+00:00
-- url     : https://prove2.me/submissions/09197424-175a-4a88-9e18-1d380dcfa322

import Mathlib
import Definitions.hex_fb.hex_a3.Def_RealQT_Ibar
import Definitions.hex_12.hex_b8.Def_RealQT_stdMap

open scoped Kronecker Matrix ComplexOrder MatrixOrder
open RealQT

private lemma stdMap_mul {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ) :
    stdMap (A * B) = stdMap A * stdMap B := by
  ext ⟨p, i⟩ ⟨q, j⟩
  simp only [stdMap, Matrix.mul_apply, Fintype.sum_prod_type_right, Fin.sum_univ_two,
    Matrix.add_apply, Matrix.kronecker_apply, Matrix.map_apply, Complex.re_sum, Complex.im_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  fin_cases p <;> fin_cases q <;>
    simp [I2, J2, Matrix.one_apply, Complex.mul_re, Complex.mul_im] <;> ring

private lemma stdMap_adj {ι : Type*} (A : Matrix ι ι ℂ) :
    stdMap Aᴴ = (stdMap A)ᵀ := by
  ext ⟨p, i⟩ ⟨q, j⟩
  fin_cases p <;> fin_cases q <;> simp [stdMap, I2, J2]

private lemma stdMap_trace {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ)
    (h : star A.trace = A.trace) : A.trace = (((stdMap A).trace / 2 : ℝ) : ℂ) := by
  have ht : (stdMap A).trace / 2 = A.trace.re := by
    simp [Matrix.trace, Fintype.sum_prod_type, Fin.sum_univ_two, stdMap, I2, J2, Complex.re_sum]
  rw [ht]
  exact (Complex.conj_eq_iff_re.mp h).symm

theorem solution {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (∀ (A B : Matrix ι ι ℂ) (a b : ℝ), stdMap (a • A + b • B) = a • stdMap A + b • stdMap B) ∧
    (∀ A B : Matrix ι ι ℂ, stdMap (A * B) = stdMap A * stdMap B) ∧
    (∀ A : Matrix ι ι ℂ, stdMap Aᴴ = (stdMap A)ᵀ) ∧
    (∀ A : Matrix ι ι ℂ, A.PosSemidef → (stdMap A).PosSemidef) ∧
    stdMap (1 : Matrix ι ι ℂ) = 1 ∧
    (∀ A : Matrix ι ι ℂ, A.IsHermitian → A.trace = (((stdMap A).trace / 2 : ℝ) : ℂ)) ∧
    (∀ A B : Matrix ι ι ℂ, A.IsHermitian → B.IsHermitian →
      (Aᴴ * B).trace = ((((stdMap A)ᵀ * stdMap B).trace / 2 : ℝ) : ℂ)) := by
  refine ⟨?_, stdMap_mul, stdMap_adj, ?_, ?_, ?_, ?_⟩
  · intro A B a b
    ext ⟨p, i⟩ ⟨q, j⟩
    simp [stdMap]
    ring
  · intro A hA
    obtain ⟨C, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
    rw [Matrix.star_eq_conjTranspose, stdMap_mul, stdMap_adj,
      ← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  · have him : (1 : Matrix ι ι ℂ).map Complex.im = 0 := by
      ext i j
      simp [Matrix.one_apply, apply_ite Complex.im]
    rw [stdMap, I2, Matrix.map_one Complex.re Complex.zero_re Complex.one_re, him,
      Matrix.kronecker_zero, add_zero, Matrix.one_kronecker_one]
  · intro A hA
    apply stdMap_trace
    rw [← Matrix.trace_conjTranspose, hA.eq]
  · intro A B hA hB
    rw [← stdMap_adj, ← stdMap_mul]
    apply stdMap_trace
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hB.eq, hA.eq, Matrix.trace_mul_comm]
