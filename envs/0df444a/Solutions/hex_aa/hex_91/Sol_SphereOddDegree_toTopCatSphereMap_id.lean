-- Prove2me | solution 1 for SphereOddDegree.toTopCatSphereMap_id
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T00:36:17.437734+00:00
-- url     : https://prove2.me/submissions/8727fcb0-31cf-4719-8760-1fdf7690c1b5

import Definitions.hex_4f.hex_21.Def_NRR_OddSphereDegree_Basic
import Mathlib.Topology.Category.TopCat.Sphere
import Definitions.hex_cb.hex_9a.Def_NRR_OddSphereDegree_TopCatBridge

set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution (n : ℕ) :
    toTopCatSphereMap (ContinuousMap.id (Sphere n)) = 𝟙 _ :=
  TopCat.hom_ext_iff.mpr rfl
end SphereOddDegree
