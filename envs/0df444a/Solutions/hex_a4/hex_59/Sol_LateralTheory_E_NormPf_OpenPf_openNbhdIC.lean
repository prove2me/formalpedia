-- Prove2me | solution 1 for LateralTheory.E.NormPf.OpenPf.openNbhdIC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:03:57.374136+00:00
-- url     : https://prove2.me/submissions/a277e74e-31cd-405e-ad2f-9a2c5259e65e

import Definitions.hex_df.hex_bb.Def_Development_EtaleCohomology_EtaleSheaves_IntegralNormalization
import Definitions.hex_6a.hex_76.Def_Development_EtaleCohomology_EtaleSheaves_IntegralNormalization_OpenPf
import Theorems.hex_92.hex_1c.Thm_LateralTheory_E_NormPf_OpenPf_aic_of_equiv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.t_E2Cut
open LateralTheory LateralTheory.E LateralTheory.E.NormPf LateralTheory.E.NormPf.OpenPf
namespace LateralTheory.E.NormPf.OpenPf
theorem _root_.solution : OpenNbhdIC := by
  intro Z U hZ hU
  have : IsIntegral Z := hZ.1
  have : Nonempty U := hU.to_subtype
  refine ⟨inferInstance, fun V hV hVne => ?_⟩
  have hV' : IsAffineOpen (U.ι ''ᵁ V) := hV.image_of_isOpenImmersion U.ι
  have hne : ((U.ι ''ᵁ V : Z.Opens) : Set Z).Nonempty := by
    obtain ⟨x, hx⟩ := hVne
    exact ⟨U.ι x, x, hx, rfl⟩
  exact aic_of_equiv (U.ι.appIso V).commRingCatIsoToRingEquiv (hZ.2 _ hV' hne)
end LateralTheory.E.NormPf.OpenPf
