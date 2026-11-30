-- Prove2me | solution 1 for SphereOddDegree.topCatSphereIso_hom_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T00:47:25.362957+00:00
-- url     : https://prove2.me/submissions/be8bb952-1b4d-4588-b396-96d699280bed

import Definitions.hex_4f.hex_21.Def_NRR_OddSphereDegree_Basic
import Mathlib.Topology.Category.TopCat.Sphere
import Definitions.hex_cb.hex_9a.Def_NRR_OddSphereDegree_TopCatBridge

set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution {n : ℕ} (x : (TopCat.sphere.{0} n : Type)) :
    (topCatSphereIso n).hom x = x.down := rfl
end SphereOddDegree
