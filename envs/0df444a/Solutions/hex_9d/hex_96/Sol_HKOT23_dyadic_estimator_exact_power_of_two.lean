-- Prove2me | solution 1 for HKOT23.dyadic_estimator_exact_power_of_two
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-05T21:25:59.577932+00:00
-- url     : https://prove2.me/submissions/7fad936c-ec45-4d41-89ad-01c42864e98f

import Mathlib
import Definitions.hex_76.hex_3d.Def_Section5Verified_Section5IntegerSpectralBridge

set_option autoImplicit false
open Classical in
theorem solution
    {d : ℕ} (f h : ℕ) (R : Fin (2^h) → Section5IntegerMatrix d)
    (hre : ∀ t i j, (R t).re i j = (R t).re j i)
    (him : ∀ t i j, (R t).im i j = -(R t).im j i) :
    let B : Section5IntegerMatrix d :=
      ⟨fun i j => ((d:ℤ)+1) * (∑ t, (R t).re i j) - if i=j then (2:ℤ)^(f+h) else 0,
       fun i j => ((d:ℤ)+1) * (∑ t, (R t).im i j)⟩
    ((2:ℂ)^(f+h))⁻¹ • B.toRational.toComplex =
      (((d:ℂ)+1)/(2:ℂ)^h) •
        (∑ t, ((2:ℂ)^f)⁻¹ • (R t).toRational.toComplex) - 1 ∧
    B.toRational.toComplex.IsHermitian := by
  classical
  intro B
  have entry (A : Section5IntegerMatrix d) (i j : Fin d) :
      A.toRational.toComplex i j = (A.re i j:ℂ) + (A.im i j:ℂ)*Complex.I := by
    simp [Section5IntegerMatrix.toRational, Section5RationalMatrix.toComplex]
  refine ⟨?_, ?_⟩
  · ext i j
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.sum_apply, smul_eq_mul, entry]
    have hs (c : ℂ) :
        (∑ t : Fin (2^h), c*((((R t).re i j:ℤ):ℂ)+(((R t).im i j:ℤ):ℂ)*Complex.I)) =
          c*((∑ t, (((R t).re i j:ℤ):ℂ)) + (∑ t, (((R t).im i j:ℤ):ℂ))*Complex.I) := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
    rw [hs]
    dsimp [B]
    push_cast
    by_cases hij : i = j
    · subst j
      simp only [if_pos rfl, Matrix.one_apply_eq]
      push_cast
      simp only [pow_add]
      field_simp
      <;> ring
    · simp only [if_neg hij, Matrix.one_apply, sub_zero, pow_add]
      field_simp
      <;> ring
  · change B.toRational.toComplex.conjTranspose = B.toRational.toComplex
    ext i j
    have hr : B.re j i = B.re i j := by
      dsimp [B]
      simp_rw [hre _ j i]
      have hj : (j = i) ↔ i = j := eq_comm
      simp only [hj]
    have hi : B.im j i = -(B.im i j) := by
      dsimp [B]
      simp_rw [him _ j i]
      rw [Finset.sum_neg_distrib, mul_neg]
    rw [Matrix.conjTranspose_apply, entry, entry, hr, hi]
    simp
