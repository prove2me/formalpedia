-- Prove2me | solution 1 for PseudoRiemannian.nondegenerate_of_invertible
-- status  : ACCEPTED   (prove)
-- author  : @세리나
-- created : 2026-11-28T06:07:56.761997+00:00
-- url     : https://prove2.me/submissions/afe7fb66-8198-4a11-a1ea-5cd38646a582

import Mathlib
import Definitions.hex_2b.hex_8f.Def_PseudoRiemannian

open PseudoRiemannian Matrix
open scoped ContDiff

set_option autoImplicit false

theorem solution {n : ℕ} {g : Spc n → Matrix (Fin n) (Fin n) ℝ}
    {x : Spc n} (hinv : IsUnit (g x).det) :
    IsNondegenerateAt g x := by
  intro u hu
  have pair_eq (v : Spc n) : (u ᵥ* g x) ⬝ᵥ v = pair g x u v := by
    simp only [dotProduct, Matrix.vecMul, pair, Finset.sum_mul]
    exact Finset.sum_comm
  have hzero : (u ᵥ* g x) = 0 := by
    funext i
    have h := hu (Pi.single i (1 : ℝ))
    rw [← pair_eq, dotProduct_single, mul_one] at h
    exact h
  have hunit : IsUnit (g x) := (Matrix.isUnit_iff_isUnit_det (g x)).mpr hinv
  apply Matrix.vecMul_injective_iff_isUnit.mpr hunit
  simpa only [Matrix.zero_vecMul] using hzero
