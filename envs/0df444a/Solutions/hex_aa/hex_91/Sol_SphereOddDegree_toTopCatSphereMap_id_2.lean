-- Prove2me | solution 2 for SphereOddDegree.toTopCatSphereMap_id
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:30:50.014931+00:00
-- url     : https://prove2.me/submissions/7d7e6b1e-f1c0-4a33-9c90-c7ad7cf648fd

import Definitions.hex_4f.hex_21.Def_NRR_OddSphereDegree_Basic
import Mathlib.Topology.Category.TopCat.Sphere
import Definitions.hex_cb.hex_9a.Def_NRR_OddSphereDegree_TopCatBridge
set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree
theorem solution (n : ℕ) :
    toTopCatSphereMap (ContinuousMap.id (Sphere n)) = 𝟙 _ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
