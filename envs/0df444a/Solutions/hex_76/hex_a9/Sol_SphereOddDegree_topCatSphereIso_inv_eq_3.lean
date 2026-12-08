-- Prove2me | solution 3 for SphereOddDegree.topCatSphereIso_inv_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:04:24.015242+00:00
-- url     : https://prove2.me/submissions/875bf573-5368-4484-88f4-ed202f807f3b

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
