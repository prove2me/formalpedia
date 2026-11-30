-- Prove2me | solution 1 for LateralTheory.E.ImageInPf.ImageInR_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:46:48.612967+00:00
-- url     : https://prove2.me/submissions/1a2d0aed-617e-4013-85f8-ef207eb982d7

import Definitions.hex_f5.hex_9a.Def_Development_EtaleCohomology_EtaleSheaves_IsClosedImmersionOfCover
import Definitions.hex_b0.hex_79.Def_Development_EtaleCohomology_EtaleSheaves_ImageInPf
import Theorems.hex_f3.hex_7c.Thm_LateralTheory_E_ImageInPf_image_in_red

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace
open LateralTheory LateralTheory.E LateralTheory.E.ImageInPf
namespace LateralTheory.E.ImageInPf
theorem _root_.solution : ImageInR := by
  intro S X₁ _ p₁ _ n U Pj qj W e P q π _ _ _ _ _ V _ hV γ _ _ j Z t a ht hat
  exact image_in_red γ _ t a hat
end LateralTheory.E.ImageInPf
