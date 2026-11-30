-- Prove2me | solution 1 for Arxiv2405_00432.ideal_instrumentation_matrix
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-11-27T15:11:50.509469+00:00
-- url     : https://prove2.me/submissions/db4eff8b-c3dc-40f8-a1b5-8cf31d3f6434

import Mathlib
import Definitions.hex_ae.hex_09.Def_Arxiv2405_00432_Basic

open Matrix
open Arxiv2405_00432
theorem solution :
    (∀ i j : Fin 4, instrMatrix i j = stokes (povmState i) j / 4) ∧
    (∀ ψ : Jones, ψ ≠ 0 → normIntensity ψ = instrMatrix *ᵥ normStokes ψ) ∧
    IsUnit instrMatrix.det := by
  have r3pos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have r3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have r3ge : 1 ≤ Real.sqrt 3 := by nlinarith
  have hxa : 0 ≤ 1 / 2 + 1 / (2 * Real.sqrt 3) := by positivity
  have hxb : 0 ≤ 1 / 2 - 1 / (2 * Real.sqrt 3) := by
    rw [sub_nonneg, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have ha2 : coefA * coefA = 1 / 2 + 1 / (2 * Real.sqrt 3) := Real.mul_self_sqrt hxa
  have hb2 : coefB * coefB = 1 / 2 - 1 / (2 * Real.sqrt 3) := Real.mul_self_sqrt hxb
  have hs13 : Real.sqrt (1 / 3) = 1 / Real.sqrt 3 := by
    rw [show (1 / 3 : ℝ) = (1 / Real.sqrt 3) ^ 2 by rw [div_pow, r3sq]; norm_num]
    exact Real.sqrt_sq (by positivity)
  have hsum : coefA * coefA + coefB * coefB = 1 := by rw [ha2, hb2]; ring
  have hdiff : coefA * coefA - coefB * coefB = Real.sqrt (1 / 3) := by
    rw [ha2, hb2, hs13]; field_simp; ring
  have hprod : 2 * (coefA * coefB) = Real.sqrt (2 / 3) := by
    have : coefA * coefB = Real.sqrt (1 / 6) := by
      unfold coefA coefB
      rw [← Real.sqrt_mul hxa]
      congr 1
      field_simp; nlinarith [r3sq]
    rw [this, show (2 / 3 : ℝ) = 2 ^ 2 * (1 / 6) by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have hdiffN : coefA * coefA - coefB * coefB = (Real.sqrt 3)⁻¹ := by rw [hdiff]; simp
  have hprodN : 2 * (coefA * coefB) = Real.sqrt 2 / Real.sqrt 3 := by rw [hprod]; simp
  have key : ∀ (φ ψ : Jones), (star ψ ⬝ᵥ ((((1 / 2 : ℂ) • vecMulVec φ (star φ))) *ᵥ ψ)).re =
      ∑ j, stokes φ j / 4 * stokes ψ j := by
    intro φ ψ
    simp only [dotProduct, mulVec, vecMulVec, Fin.sum_univ_two, Fin.sum_univ_four, stokes,
      Matrix.smul_apply, Matrix.of_apply, Pi.star_apply, smul_eq_mul, Complex.normSq_apply]
    simp [Complex.mul_re, Complex.mul_im]
    ring
  have part1 : ∀ i j : Fin 4, instrMatrix i j = stokes (povmState i) j / 4 := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [instrMatrix, stokes, povmState, Complex.normSq_apply, Complex.mul_re, Complex.mul_im] <;>
      linarith [hsum, hdiffN, hprodN]
  have hP : ∀ (i : Fin 4) (ψ : Jones), outcomeProb i ψ = ∑ j, instrMatrix i j * stokes ψ j := by
    intro i ψ
    simp only [outcomeProb, povmOp, part1]
    exact key _ _
  have hcol : ∀ ψ : Jones, ∑ i, outcomeProb i ψ = stokes ψ 0 := by
    intro ψ
    simp only [hP, Fin.sum_univ_four, instrMatrix, Matrix.smul_apply, smul_eq_mul]
    simp
    ring
  refine ⟨part1, ?_, ?_⟩
  · intro ψ hψ
    have hS : stokes ψ 0 ≠ 0 := by
      intro h0
      apply hψ
      have h0' : Complex.normSq (ψ 0) + Complex.normSq (ψ 1) = 0 := h0
      have e0 : Complex.normSq (ψ 0) = 0 := by
        linarith [Complex.normSq_nonneg (ψ 0), Complex.normSq_nonneg (ψ 1)]
      have e1 : Complex.normSq (ψ 1) = 0 := by
        linarith [Complex.normSq_nonneg (ψ 0), Complex.normSq_nonneg (ψ 1)]
      funext k; fin_cases k
      · exact Complex.normSq_eq_zero.1 e0
      · exact Complex.normSq_eq_zero.1 e1
    funext i
    simp only [normIntensity]; rw [hcol]; simp only [mulVec, dotProduct, normStokes, hP]
    rw [Finset.sum_div]
    congr 1; funext j; ring
  · have s3 : 0 < Real.sqrt (1 / 3) := Real.sqrt_pos.2 (by norm_num)
    have s23 : 0 < Real.sqrt (2 / 3) := Real.sqrt_pos.2 (by norm_num)
    have hB : ∀ s t : ℝ, Matrix.det !![1, s, t, 0; 1, s, -t, 0; 1, -s, 0, -t; 1, -s, 0, t] =
        -8 * s * t ^ 2 := by
      intro s t
      have e1 : Fin.succAbove (1 : Fin 4) (2 : Fin 3) = 3 := by decide
      have e2 : Fin.succAbove (2 : Fin 4) (2 : Fin 3) = 3 := by decide
      simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, e1, e2]
      ring
    rw [isUnit_iff_ne_zero, instrMatrix, Matrix.det_smul, hB]
    have : 0 < Real.sqrt (1 / 3) * Real.sqrt (2 / 3) ^ 2 := by positivity
    intro h
    have h4 : (0:ℝ) < (1 / 4) ^ Fintype.card (Fin 4) := by positivity
    nlinarith


