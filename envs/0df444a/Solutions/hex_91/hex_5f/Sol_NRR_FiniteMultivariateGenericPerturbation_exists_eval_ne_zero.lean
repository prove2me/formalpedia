-- Prove2me | solution 1 for NRR.FiniteMultivariateGenericPerturbation.exists_eval_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:07:31.134485+00:00
-- url     : https://prove2.me/submissions/edf427d3-d698-43c2-b943-5c1ba7bec604

import Definitions.hex_39.hex_9a.Def_NRR_PrimePolyhedron_FoxNeuwirth_FiniteGenericPerturbation
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.Polynomial
import Definitions.hex_08.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_FiniteMultivariateGenericPerturbation
import Theorems.hex_34.hex_3e.Thm_NRR_FiniteGenericPerturbation_eval_one_determinantPath
attribute [local simp] NRR.FiniteGenericPerturbation.eval_one_determinantPath



set_option autoImplicit true
open NRR
open NRR.FiniteMultivariateGenericPerturbation
open scoped BigOperators
open Polynomial MvPolynomial
variable {J I : Type*} [Fintype I]
namespace NRR.FiniteMultivariateGenericPerturbation
theorem _root_.solution (P : MvPolynomial J Real) (hP : P ≠ 0) :
    ∃ b : J → Real, MvPolynomial.eval b P ≠ 0 := by
  classical
  by_contra h
  push Not at h
  apply hP
  apply MvPolynomial.funext
  intro b
  simpa using h b
end NRR.FiniteMultivariateGenericPerturbation
