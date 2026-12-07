-- Prove2me | solution 2 for SphereOddDegree.topCatSphereHomeomorph_toTopCatSphereMap
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:26:05.807897+00:00
-- url     : https://prove2.me/submissions/5e5c2ca7-7082-473f-89d4-4089a11c8241

import Definitions.hex_4f.hex_21.Def_NRR_OddSphereDegree_Basic
import Mathlib.Topology.Category.TopCat.Sphere
import Definitions.hex_cb.hex_9a.Def_NRR_OddSphereDegree_TopCatBridge
set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree
theorem solution {n m : ℕ} (f : C(Sphere n, Sphere m))
    (x : (TopCat.sphere.{0} n : Type)) :
    topCatSphereHomeomorph m ((toTopCatSphereMap f) x)
      = f (topCatSphereHomeomorph n x) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
