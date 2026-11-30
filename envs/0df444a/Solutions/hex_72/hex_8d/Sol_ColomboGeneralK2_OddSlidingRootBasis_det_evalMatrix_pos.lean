-- Prove2me | solution 1 for ColomboGeneralK2.OddSlidingRootBasis.det_evalMatrix_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:30:33.389992+00:00
-- url     : https://prove2.me/submissions/db21853b-e6ca-4f39-935b-3bbfa63f521b

import Mathlib.LinearAlgebra.Vandermonde
import Definitions.hex_b9.hex_e3.Def_ColomboGeneralK2_OddSlidingRootBasis
import Theorems.hex_ec.hex_af.Thm_ColomboGeneralK2_OddSlidingRootBasis_det_evalMatrix_eq_crossGapProduct_mul_det_vandermonde
import Theorems.hex_72.hex_b1.Thm_ColomboGeneralK2_OddSlidingRootBasis_crossGapProduct_pos
import Theorems.hex_0d.hex_d7.Thm_ColomboGeneralK2_OddSlidingRootBasis_det_vandermonde_pos

set_option autoImplicit true
open scoped BigOperators
open Finset Matrix Polynomial
open ColomboGeneralK2 ColomboGeneralK2.OddSlidingRootBasis
variable {R : Type*} [CommRing R] [Nontrivial R]
noncomputable section
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
namespace ColomboGeneralK2.OddSlidingRootBasis
theorem _root_.solution (q : ℕ) (A B : ℕ → F) (y : Fin q → F)
    (hcross : ∀ i j : ℕ, i < j → j < q → A j < B i)
    (hy : StrictMono y) :
    0 < (evalMatrix q A B y).det := by
  rw [det_evalMatrix_eq_crossGapProduct_mul_det_vandermonde]
  exact mul_pos (crossGapProduct_pos q A B hcross) (det_vandermonde_pos hy)
end ColomboGeneralK2.OddSlidingRootBasis
