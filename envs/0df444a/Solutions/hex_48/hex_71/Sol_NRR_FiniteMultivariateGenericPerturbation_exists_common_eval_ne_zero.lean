-- Prove2me | solution 1 for NRR.FiniteMultivariateGenericPerturbation.exists_common_eval_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:08:59.532796+00:00
-- url     : https://prove2.me/submissions/8af418b7-9cb7-4d7b-aa0f-dcaa64846708

import Definitions.hex_39.hex_9a.Def_NRR_PrimePolyhedron_FoxNeuwirth_FiniteGenericPerturbation
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.Polynomial
import Definitions.hex_08.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_FiniteMultivariateGenericPerturbation
import Theorems.hex_91.hex_5f.Thm_NRR_FiniteMultivariateGenericPerturbation_exists_eval_ne_zero
import Theorems.hex_34.hex_3e.Thm_NRR_FiniteGenericPerturbation_eval_one_determinantPath
attribute [local simp] NRR.FiniteGenericPerturbation.eval_one_determinantPath



set_option autoImplicit true
open NRR
open NRR.FiniteMultivariateGenericPerturbation
open scoped BigOperators
open Polynomial MvPolynomial
variable {J I : Type*} [Fintype I]
namespace NRR.FiniteMultivariateGenericPerturbation
theorem _root_.solution
    (P : I → MvPolynomial J Real) (hP : ∀ i, P i ≠ 0) :
    ∃ b : J → Real, ∀ i, MvPolynomial.eval b (P i) ≠ 0 := by
  classical
  let Q : MvPolynomial J Real := ∏ i, P i
  have hQ : Q ≠ 0 := by
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hP i
  obtain ⟨b, hb⟩ := exists_eval_ne_zero Q hQ
  refine ⟨b, ?_⟩
  intro i hi
  apply hb
  rw [show MvPolynomial.eval b Q = ∏ x, MvPolynomial.eval b (P x) by simp [Q]]
  by_contra hprod
  exact (Finset.prod_ne_zero_iff.mp hprod i (Finset.mem_univ i)) hi
end NRR.FiniteMultivariateGenericPerturbation
