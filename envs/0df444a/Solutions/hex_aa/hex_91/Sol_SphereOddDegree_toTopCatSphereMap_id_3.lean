-- Prove2me | solution 3 for SphereOddDegree.toTopCatSphereMap_id
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:17:31.239482+00:00
-- url     : https://prove2.me/submissions/0e9b16c3-5241-4e22-b8ac-79ef16cb6036

import Definitions.hex_4f.hex_21.Def_NRR_OddSphereDegree_Basic
import Mathlib.Topology.Category.TopCat.Sphere
import Definitions.hex_cb.hex_9a.Def_NRR_OddSphereDegree_TopCatBridge
set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree
theorem solution (n : ℕ) :
    toTopCatSphereMap (ContinuousMap.id (Sphere n)) = 𝟙 _ := by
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
  | (try unfold toTopCatSphereMap; try unfold ContinuousMap.id; try unfold Sphere; first | rfl | simp_all | ring | omega | grind | aesop)
