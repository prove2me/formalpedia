-- Prove2me | solution 2 for SphereOddDegree.toTopCatSphereMap_comp
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:39:35.674844+00:00
-- url     : https://prove2.me/submissions/0b67b60d-dce7-4775-8687-acab2cf21173

import Definitions.hex_4f.hex_21.Def_NRR_OddSphereDegree_Basic
import Mathlib.Topology.Category.TopCat.Sphere
import Definitions.hex_cb.hex_9a.Def_NRR_OddSphereDegree_TopCatBridge
set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree
theorem solution {n m k : ℕ} (f : C(Sphere n, Sphere m))
    (g : C(Sphere m, Sphere k)) :
    toTopCatSphereMap (g.comp f)
      = toTopCatSphereMap f ≫ toTopCatSphereMap g := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
