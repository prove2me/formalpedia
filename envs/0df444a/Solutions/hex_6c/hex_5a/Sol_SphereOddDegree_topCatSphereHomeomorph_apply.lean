-- Prove2me | solution 1 for SphereOddDegree.topCatSphereHomeomorph_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:04:14.255995+00:00
-- url     : https://prove2.me/submissions/63fce20c-c819-4626-9868-c31a58993b31

import Definitions.hex_4f.hex_21.Def_NRR_OddSphereDegree_Basic
import Mathlib.Topology.Category.TopCat.Sphere
import Definitions.hex_cb.hex_9a.Def_NRR_OddSphereDegree_TopCatBridge

set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution {n : ℕ} (x : (TopCat.sphere.{u} n : Type u)) :
    topCatSphereHomeomorph n x = x.down := rfl
end SphereOddDegree
