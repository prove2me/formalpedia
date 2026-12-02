-- Prove2me | solution 1 for LateralTheory.E.PushPf.phi_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T15:41:26.344546+00:00
-- url     : https://prove2.me/submissions/2222529a-bb18-4217-833e-999544a8c1ab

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
namespace LateralTheory.E.PushPf
theorem _root_.solution : (phi v Q).range.subtype.comp (phi v Q).rangeRestrict = phi v Q := by ext; rfl
end LateralTheory.E.PushPf
