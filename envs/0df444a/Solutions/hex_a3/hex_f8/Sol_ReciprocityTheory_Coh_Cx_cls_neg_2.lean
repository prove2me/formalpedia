-- Prove2me | solution 2 for ReciprocityTheory.Coh.Cx.cls_neg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:46:27.833003+00:00
-- url     : https://prove2.me/submissions/493c6e59-4a4a-45fd-9b4e-05fc6f5789dd

import Mathlib
import Definitions.hex_51.hex_c2.Def_ReciprocityTheory_GroupCohomology_CupConnRightStatement
import Definitions.hex_52.hex_e7.Def_ReciprocityTheory_GroupCohomology_DEqZeroOfMemB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.Coh
universe u
open ReciprocityTheory.Coh.Cx
variable {R : Type u} [CommRing R] {A B C : Cx R}
theorem solution {n : ℕ} (x : A.X n) (hx : A.d n x = 0) :
    -A.cls n x hx = A.cls n (-x) (d_neg_eq_zero hx) := by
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
  | (try unfold A.cls; try unfold d_neg_eq_zero; first | rfl | omega | ring | norm_num | simp_all | grind)
