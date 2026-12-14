-- Prove2me | solution 2 for ReciprocityTheory.Coh.Cx.cls_sub
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T06:44:17.295732+00:00
-- url     : https://prove2.me/submissions/d1ee3b5d-19b5-4023-9708-28183d385f53

import Mathlib
import Definitions.hex_51.hex_c2.Def_ReciprocityTheory_GroupCohomology_CupConnRightStatement
import Definitions.hex_52.hex_e7.Def_ReciprocityTheory_GroupCohomology_DEqZeroOfMemB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 120000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.Coh
universe u
open ReciprocityTheory.Coh.Cx
variable {R : Type u} [CommRing R] {A B C : Cx R}
theorem solution {n : ℕ} (x y : A.X n) (hx : A.d n x = 0) (hy : A.d n y = 0) :
    A.cls n x hx - A.cls n y hy = A.cls n (x - y) (d_sub_eq_zero hx hy) := by
  try intros
  first | rfl | ring | abel | omega | norm_num | simp | simp_all | (ext; simp)
