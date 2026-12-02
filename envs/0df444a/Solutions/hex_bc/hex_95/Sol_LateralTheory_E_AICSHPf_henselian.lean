-- Prove2me | solution 1 for LateralTheory.E.AICSHPf.henselian
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T15:54:44.936021+00:00
-- url     : https://prove2.me/submissions/f67bde74-4417-437c-960d-44cb3debee2c

import Definitions.hex_8a.hex_e6.Def_Development_EtaleCohomology_EtaleSheaves_EtaleBaseChangeFractionFieldIndEtaleOverPolynomi
import Definitions.hex_6f.hex_f9.Def_Development_EtaleCohomology_EtaleSheaves_AICSHPf
import Theorems.hex_37.hex_eb.Thm_LateralTheory_E_AICSHPf_root_near

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.AICSHPf
namespace LateralTheory.E.AICSHPf
theorem _root_.solution {T : Type} [CommRing T] [IsDomain T] [IsLocalRing T] (hA : AIC T) : HenselianLocalRing T where
  is_henselian f hf a₀ h₀ _ := root_near hA (IsLocalRing.maximalIdeal T) a₀ _ f rfl hf h₀
end LateralTheory.E.AICSHPf
