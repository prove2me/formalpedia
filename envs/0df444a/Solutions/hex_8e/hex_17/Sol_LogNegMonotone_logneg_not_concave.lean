-- Prove2me | solution 1 for LogNegMonotone.logneg_not_concave
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-11T23:35:16.244939+00:00
-- url     : https://prove2.me/submissions/1b0a3f88-a6c8-411e-8501-a128895ee10d

import Mathlib
import Definitions.hex_14.hex_6d.Def_LogNegMonotone_Operations

open scoped Matrix ComplexOrder MatrixOrder
open QAlgorithms QAlgorithms.Entanglement
open QAlgorithms.Papers.Independent.Independent1.P07

noncomputable section

private abbrev QubitPair := Bool × Bool
private abbrev Operator := Matrix QubitPair QubitPair ℂ

/-- The unnormalized vector `|00⟩ + s |11⟩`. -/
private def bellVector (s : ℂ) (i : QubitPair) : ℂ :=
  if i.1 = i.2 then (if i.1 then s else 1) else 0

private def bell (s : ℂ) : Operator :=
  (1 / 2 : ℂ) • Matrix.vecMulVec (bellVector s) (star (bellVector s))

private def mixed : Operator :=
  Matrix.diagonal fun i : QubitPair => if i.1 = i.2 then (1 / 2 : ℂ) else 0

private lemma bell_density (s : ℂ) (hs : s = 1 ∨ s = -1) : IsDensityMatrix (bell s) := by
  refine ⟨(Matrix.posSemidef_vecMulVec_self_star _).smul ?_, ?_⟩
  · norm_num [Complex.le_def]
  · rcases hs with rfl | rfl <;>
      norm_num [bell, bellVector, Matrix.trace, Fintype.sum_prod_type, Fintype.sum_bool,
        Matrix.vecMulVec_apply, Pi.star_apply]

/-- The trace norm is the trace of any positive square root of the Gram matrix. -/
private lemma traceNorm_of_square (A B : Operator) (hB : B.PosSemidef)
    (h : B * B = Aᴴ * A) : traceNorm A = B.trace.re := by
  have hGram := (Matrix.posSemidef_conjTranspose_mul_self A).nonneg
  have hSqrt : cfc Real.sqrt (Aᴴ * A) = B := by
    rw [← cfcₙ_eq_cfc (f := Real.sqrt) Real.continuous_sqrt.continuousOn Real.sqrt_zero,
      ← CFC.sqrt_eq_real_sqrt _ hGram]
    exact CFC.sqrt_unique h hB.nonneg
  rw [traceNorm, hSqrt]

/-- Partial transposition makes the Bell matrix a signed permutation scaled by `1/2`. -/
private lemma bell_gram (s : ℂ) (hs : s = 1 ∨ s = -1) :
    (partialTransposeFirst (bell s))ᴴ * partialTransposeFirst (bell s) =
      ((1 / 2 : ℂ) • (1 : Operator)) * ((1 / 2 : ℂ) • (1 : Operator)) := by
  rw [Matrix.smul_mul, Matrix.mul_smul, mul_one]
  ext ⟨a, b⟩ ⟨c, d⟩
  rcases hs with rfl | rfl <;> cases a <;> cases b <;> cases c <;> cases d <;>
    norm_num [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool,
      Matrix.one_apply, partialTransposeFirst, bell, bellVector, Matrix.vecMulVec_apply,
      Pi.star_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.conj_ofNat]

private lemma logNeg_bell (s : ℂ) (hs : s = 1 ∨ s = -1) : logNeg (bell s) = 1 := by
  have hB : ((1 / 2 : ℂ) • (1 : Operator)).PosSemidef :=
    Matrix.PosSemidef.one.smul (by norm_num [Complex.le_def])
  rw [logNeg, traceNorm_of_square _ _ hB (bell_gram s hs).symm]
  have hTrace : (((1 / 2 : ℂ) • (1 : Operator)).trace).re = 2 := by
    norm_num [Matrix.trace_smul, Matrix.trace_one, Fintype.card_prod, Complex.div_re,
      Complex.normSq]
  rw [hTrace, Real.logb_self_eq_one (by norm_num)]

private lemma bell_average :
    (1 / 2 : ℂ) • bell 1 + (1 / 2 : ℂ) • bell (-1) = mixed := by
  ext ⟨a, b⟩ ⟨c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    norm_num [mixed, Matrix.diagonal_apply, Matrix.add_apply, bell, bellVector,
      Matrix.vecMulVec_apply, Pi.star_apply, Matrix.smul_apply, smul_eq_mul]

private lemma logNeg_mixed : logNeg mixed = 0 := by
  have hPos : mixed.PosSemidef := by
    apply Matrix.posSemidef_diagonal_iff.mpr
    intro i
    split <;> norm_num [Complex.le_def]
  have hPT : partialTransposeFirst mixed = mixed := by
    ext ⟨a, b⟩ ⟨c, d⟩
    cases a <;> cases b <;> cases c <;> cases d <;>
      norm_num [partialTransposeFirst, mixed, Matrix.diagonal_apply]
  have hTrace : mixed.trace.re = 1 := by
    norm_num [mixed, Matrix.trace_diagonal, Fintype.sum_prod_type, Fintype.sum_bool,
      Complex.add_re, Complex.div_re, Complex.normSq]
  rw [logNeg, hPT, traceNorm_of_square _ _ hPos (by rw [hPos.isHermitian.eq]),
    hTrace, Real.logb_one]

theorem solution :
    ∃ rho sigma : Matrix (Bool × Bool) (Bool × Bool) ℂ,
      IsDensityMatrix rho ∧ IsDensityMatrix sigma ∧
        logNeg ((1 / 2 : ℂ) • rho + (1 / 2 : ℂ) • sigma) < (logNeg rho + logNeg sigma) / 2 := by
  refine ⟨bell 1, bell (-1), bell_density 1 (Or.inl rfl), bell_density (-1) (Or.inr rfl), ?_⟩
  rw [bell_average, logNeg_mixed, logNeg_bell 1 (Or.inl rfl), logNeg_bell (-1) (Or.inr rfl)]
  norm_num
