-- Prove2me | solution 1 for SphereOddDegree.kroneckerFunctional_congr
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:49:07.578878+00:00
-- url     : https://prove2.me/submissions/4804774c-2783-4a7c-a442-605ca9f5db7d

import Definitions.hex_ac.hex_2d.Def_NRR_OddSphereDegree_AlgebraicTopology_CohomologyCupProduct
import Mathlib.Algebra.Module.Injective
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.RingTheory.Ideal.Lattice
import Definitions.hex_d9.hex_57.Def_NRR_OddSphereDegree_AlgebraicTopology_H1ClassifierZMod2

set_option autoImplicit true
open CategoryTheory AlgebraicTopology Limits
noncomputable section
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution (X : TopCat.{0}) (n : ℕ)
    {φ φ' : singularCochainGroup (ZMod 2) X n} (h : φ = φ')
    (hφ : cochainCoboundary (ZMod 2) X n φ = 0)
    (hφ' : cochainCoboundary (ZMod 2) X n φ' = 0) :
    kroneckerFunctional X n φ hφ = kroneckerFunctional X n φ' hφ' := by
  subst h; rfl
end SphereOddDegree
