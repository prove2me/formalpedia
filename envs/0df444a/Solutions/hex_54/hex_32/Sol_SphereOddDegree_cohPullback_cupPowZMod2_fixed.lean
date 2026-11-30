-- Prove2me | solution 1 for SphereOddDegree.cohPullback_cupPowZMod2_fixed
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:41:07.431747+00:00
-- url     : https://prove2.me/submissions/1f27ed20-e468-4c25-aca5-c6d47c7d8c3d

import Definitions.hex_49.hex_1e.Def_NRR_OddSphereDegree_AlgebraicTopology_CochainCupLeibniz
import Mathlib.Algebra.Homology.ConcreteCategory
import Definitions.hex_ac.hex_2d.Def_NRR_OddSphereDegree_AlgebraicTopology_CohomologyCupProduct
import Theorems.hex_f7.hex_f6.Thm_SphereOddDegree_cohPullback_cupPowZMod2

set_option autoImplicit true
open CategoryTheory Limits AlgebraicTopology SphereOddDegree.AlexanderWhitney
open SphereOddDegree
noncomputable section
namespace SphereOddDegree
theorem _root_.solution {X : TopCat.{0}} (f : X ⟶ X) (a : cohomologyZMod2 X 1)
    (ha : (cohPullback f 1).hom a = a) (n : ℕ) :
    (cohPullback f n).hom (cupPowZMod2 a n) = cupPowZMod2 a n := by
  rw [cohPullback_cupPowZMod2, ha]
end SphereOddDegree
