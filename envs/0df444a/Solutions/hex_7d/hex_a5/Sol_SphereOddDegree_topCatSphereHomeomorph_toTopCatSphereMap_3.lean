-- Prove2me | solution 3 for SphereOddDegree.topCatSphereHomeomorph_toTopCatSphereMap
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:06:23.342486+00:00
-- url     : https://prove2.me/submissions/1e56d74c-f569-4931-9ef8-ca335990305a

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
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold topCatSphereHomeomorph; try unfold toTopCatSphereMap; first | rfl | omega | ring | norm_num | simp_all | grind)
