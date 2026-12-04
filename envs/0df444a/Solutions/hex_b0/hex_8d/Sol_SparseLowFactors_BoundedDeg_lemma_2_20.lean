-- Prove2me | solution 1 for SparseLowFactors.BoundedDeg.lemma_2_20
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T11:47:10.193511+00:00
-- url     : https://prove2.me/submissions/8661d2b3-1bb9-4a82-9b43-453e1d46bcb1

import Mathlib
import Definitions.hex_07.hex_68.Def_SparseLowFactors_BoundedDeg_Sylvester

open Polynomial SparseLowFactors.BoundedDeg

theorem coeff_comp_C_mul_X' {K : Type} [Field K] (p : K[X]) (g : K) (m : ℕ) :
    (p.comp (C g * X)).coeff m = g ^ m * p.coeff m := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [add_comp, hp, hq, mul_add]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial]
    simp only [mul_comp, C_comp, X_pow_comp, mul_pow, ← C_pow, ← mul_assoc, ← C_mul, coeff_C_mul_X_pow]
    split_ifs with h <;> simp [h, mul_comm]

theorem solution (F : Type) [Field F] (n k : ℕ) (f : Polynomial (MvPolynomial (Fin n) F))
    (hk : f.natDegree = k) (g : FractionRing (MvPolynomial (Fin n) F)) (hg : g ≠ 0) :
    let fK : Polynomial (FractionRing (MvPolynomial (Fin n) F)) :=
      f.map (algebraMap (MvPolynomial (Fin n) F) (FractionRing (MvPolynomial (Fin n) F)))
    let fbar : Polynomial (FractionRing (MvPolynomial (Fin n) F)) := fK.comp (C g * X)
    syl fbar (derivative fbar) k (k - 1) =
      Matrix.diagonal (fun i : Fin (k + (k - 1)) => (g ^ ((i : ℕ) + 1))⁻¹) *
        syl fK (derivative fK) k (k - 1) *
        Matrix.diagonal (fun j : Fin (k + (k - 1)) =>
          if (j : ℕ) < k - 1 then g ^ (k + 1 + (j : ℕ)) else g ^ (k + 1 + ((j : ℕ) - (k - 1)))) := by
  intro fK fbar
  have hd : derivative fbar = (derivative fK).comp (C g * X) * C g := by
    simp only [fbar]
    rw [derivative_comp, mul_comm]
    simp
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [syl, Matrix.of_apply, hd, coeff_mul_C, fbar, coeff_comp_C_mul_X']
  obtain ⟨i, hi⟩ := i
  obtain ⟨j, hj⟩ := j
  simp only
  have hg' : g ^ (i + 1) ≠ 0 := pow_ne_zero _ hg
  split_ifs with h1 h2 h3
  · rw [show k + 1 + j = (i + 1) + (k - (i - j)) by omega, pow_add]
    field_simp
    ring
  · simp
  · rw [show k + 1 + (j - (k - 1)) = (i + 1) + (k - 1 - (i - (j - (k - 1)))) + 1 by omega,
      pow_add, pow_add, pow_one]
    field_simp
    ring
  · simp
