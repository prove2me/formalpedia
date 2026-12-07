-- Prove2me | solution 2 for LateralTheory.E.PushPf.phi_comp
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T10:50:04.985605+00:00
-- url     : https://prove2.me/submissions/08cd50a7-d222-4c33-a595-837702d3f951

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
