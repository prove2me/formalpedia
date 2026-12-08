-- Prove2me | solution 3 for LateralTheory.E.PushPf.phi_comp
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:40:50.378256+00:00
-- url     : https://prove2.me/submissions/eeec1d79-0547-4212-8a7d-2a863b2e0e6b

import Definitions.hex_8c.hex_73.Def_Development_EtaleCohomology_EtaleSheaves_AlgResPropsPf
import Definitions.hex_f7.hex_24.Def_Development_EtaleCohomology_EtaleSheaves_PushPf
import Theorems.hex_26.hex_33.Thm_LateralTheory_E_t_E3Cut_RE_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits Polynomial
open LateralTheory LateralTheory.E LateralTheory.E.PushPf
open LateralTheory.E.t_E3Cut
variable {C D : Type} [CommRing C] [CommRing D] (v : C →+* D) (Q : Ideal D) [Q.IsPrime]
theorem solution : (phi v Q).range.subtype.comp (phi v Q).rangeRestrict = phi v Q := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold phi; try unfold range.subtype.comp; try unfold rangeRestrict; first | rfl | ring | abel | norm_num | simp_all | grind)
