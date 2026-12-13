-- Prove2me | solution 2 for SphereOddDegree.topCatSphereHomeomorph_symm_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:22:10.827793+00:00
-- url     : https://prove2.me/submissions/8c36489d-adc7-440f-bed0-2d034710b96d

import Definitions.hex_4f.hex_21.Def_NRR_OddSphereDegree_Basic
import Mathlib.Topology.Category.TopCat.Sphere
import Definitions.hex_cb.hex_9a.Def_NRR_OddSphereDegree_TopCatBridge
set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree
theorem solution {n : ℕ} (y : Sphere n) :
    (topCatSphereHomeomorph n).symm y = (ULift.up y : (TopCat.sphere.{u} n : Type u)) := by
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
