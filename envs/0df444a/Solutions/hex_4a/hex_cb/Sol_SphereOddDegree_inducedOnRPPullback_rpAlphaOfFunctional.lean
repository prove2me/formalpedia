-- Prove2me | solution 1 for SphereOddDegree.inducedOnRPPullback_rpAlphaOfFunctional
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:15:47.35679+00:00
-- url     : https://prove2.me/submissions/a3f565b6-cce3-4447-8a7e-52255905866c

import Definitions.hex_e4.hex_80.Def_NRR_OddSphereDegree_AlgebraicTopology_KroneckerNaturality
import Definitions.hex_49.hex_5e.Def_NRR_OddSphereDegree_AlgebraicTopology_InducedOnRPCohomology
import Definitions.hex_e9.hex_8d.Def_NRR_OddSphereDegree_MonodromyCharacter
import Definitions.hex_d0.hex_83.Def_NRR_OddSphereDegree_ConstructRPAlpha
import Theorems.hex_3e.hex_0d.Thm_SphereOddDegree_rpAlphaOfFunctional_spec
import Theorems.hex_31.hex_d6.Thm_SphereOddDegree_kroneckerMap_naturality_apply


set_option autoImplicit true
open CategoryTheory AlgebraicTopology
noncomputable section
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution (n : ℕ)
    (f : C(Sphere n, Sphere n)) (hf : IsOddMap f)
    (g : homologyZMod2 (TopCat.of (RP n)) 1 →ₗ[ZMod 2] ZMod 2)
    (hg : g.comp (homologyPushZMod2 (TopCat.ofHom (inducedOnRP f hf)) 1).hom = g) :
    (inducedOnRPPullback f hf 1).hom (rpAlphaOfFunctional n g)
      = rpAlphaOfFunctional n g := by
  apply kroneckerMap_injective (TopCat.of (RP n)) 1
  have key := kroneckerMap_naturality_apply (TopCat.ofHom (inducedOnRP f hf)) 1
    (rpAlphaOfFunctional n g)
  rw [rpAlphaOfFunctional_spec, hg] at key
  rw [rpAlphaOfFunctional_spec]
  exact key
end SphereOddDegree
