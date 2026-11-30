-- Prove2me | solution 1 for SphereOddDegree.kroneckerFunctional_coboundary
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:46:40.427008+00:00
-- url     : https://prove2.me/submissions/9fa3b9b8-aa51-4d5a-9ce2-446f37a0be39

import Definitions.hex_ac.hex_2d.Def_NRR_OddSphereDegree_AlgebraicTopology_CohomologyCupProduct
import Mathlib.Algebra.Module.Injective
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.RingTheory.Ideal.Lattice
import Definitions.hex_d9.hex_57.Def_NRR_OddSphereDegree_AlgebraicTopology_H1ClassifierZMod2
import Theorems.hex_f4.hex_d9.Thm_SphereOddDegree_homology_hom_ext

set_option autoImplicit true
open CategoryTheory AlgebraicTopology Limits
noncomputable section
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution (X : TopCat.{0}) (m : ℕ)
    (η : singularCochainGroup (ZMod 2) X m)
    (hcoc : cochainCoboundary (ZMod 2) X (m + 1) (cochainCoboundary (ZMod 2) X m η) = 0) :
    kroneckerFunctional X (m + 1) (cochainCoboundary (ZMod 2) X m η) hcoc = 0 := by
  apply homology_hom_ext
  rw [kroneckerFunctional_homologyπ, comp_zero]
  change (chainCxZMod2 X).iCycles (m + 1) ≫ ((chainCxZMod2 X).d (m + 1) m ≫ η) = 0
  rw [← Category.assoc, (chainCxZMod2 X).iCycles_d, zero_comp]
end SphereOddDegree
