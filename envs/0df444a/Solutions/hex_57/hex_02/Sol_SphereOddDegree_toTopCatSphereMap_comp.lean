-- Prove2me | solution 1 for SphereOddDegree.toTopCatSphereMap_comp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:20:08.740851+00:00
-- url     : https://prove2.me/submissions/1691a7c3-a34e-4f51-bb79-0632868bc2b8

import Definitions.hex_4f.hex_21.Def_NRR_OddSphereDegree_Basic
import Mathlib.Topology.Category.TopCat.Sphere
import Definitions.hex_cb.hex_9a.Def_NRR_OddSphereDegree_TopCatBridge
import Theorems.hex_6c.hex_5a.Thm_SphereOddDegree_topCatSphereHomeomorph_apply
import Theorems.hex_a2.hex_16.Thm_SphereOddDegree_topCatSphereHomeomorph_symm_apply
import Theorems.hex_94.hex_48.Thm_SphereOddDegree_topCatSphereIso_hom_apply
import Theorems.hex_c0.hex_dd.Thm_SphereOddDegree_topCatSphereIso_inv_apply
import Theorems.hex_c1.hex_af.Thm_SphereOddDegree_toTopCatSphereMap_apply
import Theorems.hex_aa.hex_91.Thm_SphereOddDegree_toTopCatSphereMap_id
attribute [local simp] SphereOddDegree.topCatSphereHomeomorph_apply
attribute [local simp] SphereOddDegree.topCatSphereHomeomorph_symm_apply
attribute [local simp] SphereOddDegree.topCatSphereIso_hom_apply
attribute [local simp] SphereOddDegree.topCatSphereIso_inv_apply
attribute [local simp] SphereOddDegree.toTopCatSphereMap_apply
attribute [local simp] SphereOddDegree.toTopCatSphereMap_id

set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution {n m k : ℕ} (f : C(Sphere n, Sphere m))
    (g : C(Sphere m, Sphere k)) :
    toTopCatSphereMap (g.comp f)
      = toTopCatSphereMap f ≫ toTopCatSphereMap g := by
  unfold toTopCatSphereMap
  simp [TopCat.ofHom_comp]
end SphereOddDegree
