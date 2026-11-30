-- Prove2me | solution 1 for NRR.FiniteGenericPerturbation.exists_small_positive_avoiding
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:09:10.729764+00:00
-- url     : https://prove2.me/submissions/7e3dafaa-1b33-4239-9bf2-6c616306e925

import Mathlib
import Definitions.hex_39.hex_9a.Def_NRR_PrimePolyhedron_FoxNeuwirth_FiniteGenericPerturbation
import Theorems.hex_97.hex_d7.Thm_NRR_FiniteGenericPerturbation_finite_badParameters

set_option autoImplicit true
open NRR
open NRR.FiniteGenericPerturbation
open scoped BigOperators
open Polynomial
variable {n I : Type*} [Fintype n] [DecidableEq n]
namespace NRR.FiniteGenericPerturbation
theorem _root_.solution
    [Fintype I] (P : I → Real[X]) (hP : ∀ i, P i ≠ 0)
    {eps : Real} (heps : 0 < eps) :
    ∃ t : Real, 0 < t ∧ t < eps ∧ ∀ i, eval t (P i) ≠ 0 := by
  classical
  let bad : Set Real := {t : Real | ∃ i, eval t (P i) = 0}
  have hbad : bad.Finite := finite_badParameters P hP
  have hinfinite : Set.Infinite (Set.Ioo (0 : Real) eps) := Set.Ioo_infinite heps
  obtain ⟨t, htI, htbad⟩ := hinfinite.exists_notMem_finset hbad.toFinset
  refine ⟨t, htI.1, htI.2, ?_⟩
  intro i hi
  apply htbad
  exact hbad.mem_toFinset.mpr ⟨i, hi⟩
end NRR.FiniteGenericPerturbation
