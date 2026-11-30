-- Prove2me | solution 1 for SphereOddDegree.topCatSphereHomeomorph_symm_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T00:26:57.935171+00:00
-- url     : https://prove2.me/submissions/31a7d4da-3c35-461c-b2dc-fedfa2b4474b

import Definitions.hex_4f.hex_21.Def_NRR_OddSphereDegree_Basic
import Mathlib.Topology.Category.TopCat.Sphere
import Definitions.hex_cb.hex_9a.Def_NRR_OddSphereDegree_TopCatBridge

set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution {n : ℕ} (y : Sphere n) :
    (topCatSphereHomeomorph n).symm y = (ULift.up y : (TopCat.sphere.{u} n : Type u)) :=
  rfl
end SphereOddDegree
