-- Prove2me | solution 1 for LateralTheory.E.ContIndPf.good_affine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:07:54.096229+00:00
-- url     : https://prove2.me/submissions/9a66b0cf-8a5b-4d9f-9d20-66789ffd85b5

import Definitions.hex_95.hex_f5.Def_Development_EtaleCohomology_EtaleSheaves_ContPf
import Definitions.hex_b1.hex_38.Def_Development_EtaleCohomology_EtaleSheaves_ContIndPf
import Theorems.hex_8a.hex_25.Thm_LateralTheory_E_ContIndPf_image_inf
import Theorems.hex_be.hex_63.Thm_LateralTheory_E_ContIndPf_affine_preimage
import Theorems.hex_08.hex_4f.Thm_LateralTheory_E_ContIndPf_good_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open LateralTheory LateralTheory.E LateralTheory.E.ContIndPf
variable {X : Scheme.{0}}
namespace LateralTheory.E.ContIndPf
theorem _root_.solution (A W : X.Opens) (hA : IsAffineOpen A) (hW : W ≤ A) : Good W.toScheme := by
  apply good_of W
  intro C D hC hD hC' hD'
  have : IsAffine A.toScheme := hA
  have h1 := (affine_preimage A (hC.trans hW) hC').inf (affine_preimage A (hD.trans hW) hD')
  have h2 := h1.image_of_isOpenImmersion A.ι
  rwa [image_inf, A.ι.image_preimage_eq_opensRange_inf, A.ι.image_preimage_eq_opensRange_inf,
    Scheme.Opens.opensRange_ι, inf_eq_right.2 (hC.trans hW), inf_eq_right.2 (hD.trans hW)] at h2
end LateralTheory.E.ContIndPf
