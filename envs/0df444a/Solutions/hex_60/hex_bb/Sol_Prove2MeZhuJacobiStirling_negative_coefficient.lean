-- Prove2me | solution 1 for Prove2MeZhuJacobiStirling.negative_coefficient
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-08T17:49:35.379638+00:00
-- url     : https://prove2.me/submissions/775eb8bb-5fdd-47e6-975c-717ad0645aa2

import Definitions.hex_3e.hex_ba.Def_Prove2MeZhuJacobiStirling
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false

open Prove2MeZhuJacobiStirling MvPolynomial
open scoped BigOperators

private theorem det_identity {R : Type*} [CommRing R] (a b x : R) :
    (Matrix.of (fun i j : Fin 3 => row a b x (i.val + j.val))).det =
      2 * x ^ 3 * ((a + b) * (2 * a + b) * (3 * a + b) - 2 * a ^ 2 * x) := by
  norm_num [Matrix.det_fin_three, Matrix.of_apply, row, entry, Finset.sum_range_succ]
  ring

theorem solution :
    (minor (fun i : Fin 3 => i.val) (fun j : Fin 3 => j.val)).coeff
      (Finsupp.single 0 2 + Finsupp.single 2 4) = -4 ∧ ¬ CoefficientwisePositive := by
  have hpoly : minor (fun i : Fin 3 => i.val) (fun j : Fin 3 => j.val) =
      C (12 : ℤ) * ((X 0 : Poly) ^ 3 * X 2 ^ 3) +
      C (22 : ℤ) * ((X 0 : Poly) ^ 2 * X 1 * X 2 ^ 3) +
      C (12 : ℤ) * ((X 0 : Poly) * X 1 ^ 2 * X 2 ^ 3) +
      C (2 : ℤ) * ((X 1 : Poly) ^ 3 * X 2 ^ 3) +
      C (-4 : ℤ) * ((X 0 : Poly) ^ 2 * X 2 ^ 4) := by
    rw [minor, det_identity]
    norm_num
    ring
  have hcoeff : (minor (fun i : Fin 3 => i.val) (fun j : Fin 3 => j.val)).coeff
      (Finsupp.single 0 2 + Finsupp.single 2 4) = -4 := by
    rw [hpoly]
    simp only [MvPolynomial.coeff_add, MvPolynomial.coeff_C_mul,
      MvPolynomial.X_pow_eq_monomial]
    simp only [MvPolynomial.X, MvPolynomial.monomial_mul,
      MvPolynomial.coeff_monomial, mul_one]
    norm_num [Finsupp.ext_iff, Fin.forall_fin_succ, Finsupp.single_apply]
    decide
  refine ⟨hcoeff, ?_⟩
  intro h
  have hn := h 3 (fun i : Fin 3 => i.val) (fun j : Fin 3 => j.val)
    (fun _ _ h => h) (fun _ _ h => h)
    (Finsupp.single 0 2 + Finsupp.single 2 4)
  rw [hcoeff] at hn
  norm_num at hn
