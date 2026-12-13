-- Prove2me | solution 2 for SphereOddDegree.topCatSphereHomeomorph_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:22:09.592482+00:00
-- url     : https://prove2.me/submissions/71af98cc-65cf-4ed7-872a-f21c47be3753

import Definitions.hex_4f.hex_21.Def_NRR_OddSphereDegree_Basic
import Mathlib.Topology.Category.TopCat.Sphere
import Definitions.hex_cb.hex_9a.Def_NRR_OddSphereDegree_TopCatBridge
set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree
theorem solution {n : ℕ} (x : (TopCat.sphere.{u} n : Type u)) :
    topCatSphereHomeomorph n x = x.down := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold topCatSphereHomeomorph; try unfold x.down; first | rfl | simp_all | ring | omega | grind | aesop)
