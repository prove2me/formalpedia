-- Prove2me | solution 1 for NRR.FiniteGenericPerturbation.finite_badParameters
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:07:30.738197+00:00
-- url     : https://prove2.me/submissions/c47fca4f-66c2-4f0c-911b-73e0552f365b

import Mathlib
import Definitions.hex_39.hex_9a.Def_NRR_PrimePolyhedron_FoxNeuwirth_FiniteGenericPerturbation
import Theorems.hex_34.hex_3e.Thm_NRR_FiniteGenericPerturbation_eval_one_determinantPath
attribute [local simp] NRR.FiniteGenericPerturbation.eval_one_determinantPath

set_option autoImplicit true
open NRR
open NRR.FiniteGenericPerturbation
open scoped BigOperators
open Polynomial
variable {n I : Type*} [Fintype n] [DecidableEq n]
namespace NRR.FiniteGenericPerturbation
theorem _root_.solution
    [Fintype I] (P : I → Real[X]) (hP : ∀ i, P i ≠ 0) :
    Set.Finite {t : Real | ∃ i, eval t (P i) = 0} := by
  classical
  have hi : ∀ i, Set.Finite (Polynomial.rootSet (P i) Real) :=
    fun i => Polynomial.rootSet_finite (P i) Real
  have hu : Set.Finite (⋃ i, Polynomial.rootSet (P i) Real) :=
    Set.finite_iUnion fun i => hi i
  apply hu.subset
  rintro t ⟨i, hit⟩
  exact Set.mem_iUnion.2 ⟨i, by simpa [Polynomial.mem_rootSet, hP i] using hit⟩
end NRR.FiniteGenericPerturbation
