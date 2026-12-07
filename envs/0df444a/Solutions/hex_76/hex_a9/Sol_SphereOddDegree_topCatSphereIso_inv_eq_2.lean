-- Prove2me | solution 2 for SphereOddDegree.topCatSphereIso_inv_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:42:04.988032+00:00
-- url     : https://prove2.me/submissions/42912a76-caa4-4d4f-b753-1b42890d3262

import Definitions.hex_4f.hex_21.Def_NRR_OddSphereDegree_Basic
import Mathlib.Topology.Category.TopCat.Sphere
import Definitions.hex_cb.hex_9a.Def_NRR_OddSphereDegree_TopCatBridge
set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree
theorem solution {n : ℕ} :
    (topCatSphereIso n).inv
      = TopCat.ofHom (X := TopCat.of (Sphere n)) (Y := TopCat.sphere.{0} n)
          ((topCatSphereHomeomorph n).symm : C(Sphere n, (TopCat.sphere.{0} n : Type))) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
