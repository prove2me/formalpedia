-- Prove2me | solution 1 for ColomboGeneralK2.OddSlidingRootBasis.slidingRoot_monic
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:28:36.278404+00:00
-- url     : https://prove2.me/submissions/9a012b53-3c7e-464e-b699-f1720f69b84a

import Mathlib.LinearAlgebra.Vandermonde
import Definitions.hex_b9.hex_e3.Def_ColomboGeneralK2_OddSlidingRootBasis

set_option autoImplicit true
open scoped BigOperators
open Finset Matrix Polynomial
open ColomboGeneralK2 ColomboGeneralK2.OddSlidingRootBasis
variable {R : Type*} [CommRing R] [Nontrivial R]
noncomputable section
omit [Nontrivial R]
namespace ColomboGeneralK2.OddSlidingRootBasis
theorem _root_.solution (q : ℕ) (A B : ℕ → R) (v : Fin q) :
    (slidingRoot q A B v).Monic := by
  classical
  exact
    (monic_prod_of_monic (range (v : ℕ)) _ fun h _ ↦ monic_X_sub_C (B h)).mul
      (monic_prod_of_monic (Ico ((v : ℕ) + 1) q) _ fun h _ ↦ monic_X_sub_C (A h))
end ColomboGeneralK2.OddSlidingRootBasis
