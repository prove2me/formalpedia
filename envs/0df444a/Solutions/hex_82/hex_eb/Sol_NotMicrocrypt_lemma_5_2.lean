-- Prove2me | solution 1 for NotMicrocrypt.lemma_5_2
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:14:18.192578+00:00
-- url     : https://prove2.me/submissions/d0273c57-0458-4453-9d64-47d7f3301c21

import Mathlib
import Definitions.hex_21.hex_86.Def_NotMicrocrypt_SwapMeas

open scoped BigOperators Matrix ComplexOrder
open NotMicrocrypt

private lemma pure_expectation {ι : Type} [Fintype ι] (U : Matrix ι ι ℂ) (v w : ι → ℂ) :
    (star w ⬝ᵥ ((U * ((1 / 2 : ℂ) • proj v) * Uᴴ) *ᵥ w)).re =
      (1 / 2 : ℝ) * ‖star w ⬝ᵥ (U *ᵥ v)‖ ^ 2 := by
  rw [proj, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul,
    ← Matrix.star_mulVec, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    Matrix.dotProduct_mulVec, Matrix.vecMul_vecMulVec, smul_dotProduct, smul_eq_mul,
    Matrix.star_dotProduct (U *ᵥ v) w, Complex.star_def, Complex.mul_conj,
    Complex.normSq_eq_norm_sq]
  norm_num [Complex.mul_re]
  rw [← Complex.ofReal_pow, Complex.ofReal_re]

private lemma controlled_entry {X : Type} [Fintype X] [DecidableEq X]
    (v : Bool × X × X → ℂ) (b : Bool) (x y : X) :
    (cswap *ᵥ v) (b, x, y) = if b then v (true, y, x) else v (false, x, y) := by
  cases b <;> simp [Matrix.mulVec, dotProduct, cswap, Fintype.sum_prod_type,
    ite_and, ite_mul, Finset.sum_ite_irrel]

private lemma swap_overlap {X : Type} [Fintype X] [DecidableEq X]
    (v : Bool × X × X → ℂ) (a s : Bool) (x y : X) :
    star (swapMeasVec a s x y) ⬝ᵥ (cswap *ᵥ v) =
      (v (false, x, y) + (sigmaOf s : ℂ) * Complex.exp (-((alphaOf a : ℂ) * Complex.I)) *
        v (true, y, x)) / (Real.sqrt 2 : ℂ) := by
  simp [dotProduct, swapMeasVec, Fintype.sum_prod_type, ite_and, apply_ite (starRingEnd ℂ),
    ite_mul, Finset.sum_ite_irrel, ← Complex.exp_conj, controlled_entry]
  ring

theorem solution {X : Type} [Fintype X] [DecidableEq X] :
    (∀ (ψ : X → ℂ) (q : X → ℝ), IsUnitVec ψ → IsDist q → ∀ (a s : Bool) (x y : X),
      R ψ q (a, s, x, y) = (1 / 8) * ‖ψ x * (Real.sqrt (q y) : ℂ) +
        (sigmaOf s : ℂ) * Complex.exp (-((alphaOf a : ℂ) * Complex.I)) * (Real.sqrt (q x) : ℂ) * ψ y‖ ^ 2) ∧
    (∀ (ψj ψk0 : X → ℂ), IsUnitVec ψj → IsUnitVec ψk0 → ∀ (a s : Bool) (x y : X),
      R ψj (basisDist ψk0) (a, s, x, y) = (1 / 8) * ‖ψj x * ((‖ψk0 y‖ : ℝ) : ℂ) +
        (sigmaOf s : ℂ) * Complex.exp (-((alphaOf a : ℂ) * Complex.I)) * ((‖ψk0 x‖ : ℝ) : ℂ) * ψj y‖ ^ 2) := by
  have law (ψ : X → ℂ) (q : X → ℝ) (a s : Bool) (x y : X) :
      R ψ q (a, s, x, y) = (1 / 8) * ‖ψ x * (Real.sqrt (q y) : ℂ) +
        (sigmaOf s : ℂ) * Complex.exp (-((alphaOf a : ℂ) * Complex.I)) * (Real.sqrt (q x) : ℂ) * ψ y‖ ^ 2 := by
    let v : Bool × X × X → ℂ := fun i => tensorVec ψ (qsample q) i.2
    have hin : swapInput (proj (tensorVec ψ (qsample q))) = (1 / 2 : ℂ) • proj v := by
      rfl
    simp only [R, swapLaw, hin, pure_expectation, swap_overlap, v, tensorVec, qsample]
    rw [mul_comm (ψ y), ← mul_assoc _ (Real.sqrt (q x) : ℂ) (ψ y), norm_div,
      Complex.norm_of_nonneg (Real.sqrt_nonneg _), div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  refine ⟨fun ψ q _ _ => law ψ q, ?_⟩
  intro ψj ψk0 _ _ a s x y
  simpa only [basisDist, Real.sqrt_sq (norm_nonneg _)] using law ψj (basisDist ψk0) a s x y
