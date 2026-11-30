-- Prove2me | solution 1 for ColomboGeneralK2.OddSlidingRootBasis.crossGapProduct_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:28:48.920139+00:00
-- url     : https://prove2.me/submissions/7d3ab7c6-e560-4347-a7dd-93ccc454d22e

import Mathlib.LinearAlgebra.Vandermonde
import Definitions.hex_b9.hex_e3.Def_ColomboGeneralK2_OddSlidingRootBasis

set_option autoImplicit true
open scoped BigOperators
open Finset Matrix Polynomial
open ColomboGeneralK2 ColomboGeneralK2.OddSlidingRootBasis
variable {R : Type*} [CommRing R] [Nontrivial R]
noncomputable section
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
namespace ColomboGeneralK2.OddSlidingRootBasis
theorem _root_.solution (q : ℕ) (A B : ℕ → F)
    (hcross : ∀ i j : ℕ, i < j → j < q → A j < B i) :
    0 < crossGapProduct q A B := by
  rw [crossGapProduct]
  apply Finset.prod_pos
  intro i hi
  apply Finset.prod_pos
  intro j hj
  rw [sub_pos]
  exact hcross i j (by have := (Finset.mem_Ico.mp hj).1; omega)
    (Finset.mem_Ico.mp hj).2
end ColomboGeneralK2.OddSlidingRootBasis
