-- Prove2me | solution 1 for SphereOddDegree.chainCxZMod2_iCycles_ker
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:49:16.603405+00:00
-- url     : https://prove2.me/submissions/2c5d6197-b6db-4c32-bf54-23aa6f8a581c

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
theorem _root_.solution (X : TopCat.{0}) (n : ℕ) :
    LinearMap.ker ((chainCxZMod2 X).iCycles n).hom = ⊥ := by
  rw [LinearMap.ker_eq_bot]
  exact (ModuleCat.mono_iff_injective ((chainCxZMod2 X).iCycles n)).1 inferInstance
end SphereOddDegree
