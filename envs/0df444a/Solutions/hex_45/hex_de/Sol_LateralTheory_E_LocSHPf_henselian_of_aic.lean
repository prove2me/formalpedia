-- Prove2me | solution 1 for LateralTheory.E.LocSHPf.henselian_of_aic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:03:47.916713+00:00
-- url     : https://prove2.me/submissions/f71e0d63-acd0-452b-b8b3-7a26f84f4a0b

import Definitions.hex_9e.hex_60.Def_Development_EtaleCohomology_EtaleSheaves_ZarLocalPf
import Definitions.hex_5c.hex_bf.Def_Development_EtaleCohomology_EtaleSheaves_LocSHPf
import Theorems.hex_99.hex_a4.Thm_LateralTheory_E_LocSHPf_root_near

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial IsLocalRing GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LocSHPf
namespace LateralTheory.E.LocSHPf
theorem _root_.solution (R : Type) [CommRing R] [IsLocalRing R] (hR : AIC R) : HenselianLocalRing R where
  is_henselian f hf a₀ he _ := root_near R hR a₀ _ f rfl hf he
end LateralTheory.E.LocSHPf
