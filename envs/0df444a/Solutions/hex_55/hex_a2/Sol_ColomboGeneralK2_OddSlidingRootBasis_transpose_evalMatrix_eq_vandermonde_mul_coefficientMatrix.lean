-- Prove2me | solution 1 for ColomboGeneralK2.OddSlidingRootBasis.transpose_evalMatrix_eq_vandermonde_mul_coefficientMatrix
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:28:38.226733+00:00
-- url     : https://prove2.me/submissions/90af398b-72b2-45de-afe2-559e8948d67b

import Mathlib.LinearAlgebra.Vandermonde
import Definitions.hex_b9.hex_e3.Def_ColomboGeneralK2_OddSlidingRootBasis
import Theorems.hex_02.hex_4c.Thm_ColomboGeneralK2_OddSlidingRootBasis_slidingRoot_natDegree

set_option autoImplicit true
open scoped BigOperators
open Finset Matrix Polynomial
open ColomboGeneralK2 ColomboGeneralK2.OddSlidingRootBasis
variable {R : Type*} [CommRing R] [Nontrivial R]
noncomputable section
namespace ColomboGeneralK2.OddSlidingRootBasis
theorem _root_.solution
    (q : ℕ) (A B : ℕ → R) (y : Fin q → R) :
    (evalMatrix q A B y)ᵀ =
      Matrix.vandermonde y * coefficientMatrix q A B := by
  classical
  ext i j
  change (slidingRoot q A B j).eval (y i) =
    ∑ k : Fin q, y i ^ (k : ℕ) * (slidingRoot q A B j).coeff k
  have hdeg : (slidingRoot q A B j).natDegree < q := by
    rw [slidingRoot_natDegree]
    have hq : 0 < q := Nat.zero_lt_of_lt j.isLt
    omega
  have hsupp : (slidingRoot q A B j).support ⊆ range q :=
    supp_subset_range hdeg
  simp_rw [eval, eval₂]
  rw [sum_eq_of_subset _ (fun k => zero_mul ((y i) ^ k)) hsupp,
    ← Fin.sum_univ_eq_sum_range]
  congr
  ext k
  rw [RingHom.id_apply, mul_comm]
end ColomboGeneralK2.OddSlidingRootBasis
