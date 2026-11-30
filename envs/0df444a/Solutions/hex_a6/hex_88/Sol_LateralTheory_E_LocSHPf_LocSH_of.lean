-- Prove2me | solution 1 for LateralTheory.E.LocSHPf.LocSH_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:07:49.19667+00:00
-- url     : https://prove2.me/submissions/6863fcbb-8506-4ac1-8afe-25a73cfd816e

import Definitions.hex_9e.hex_60.Def_Development_EtaleCohomology_EtaleSheaves_ZarLocalPf
import Definitions.hex_5c.hex_bf.Def_Development_EtaleCohomology_EtaleSheaves_LocSHPf
import Theorems.hex_29.hex_18.Thm_LateralTheory_E_LocSHPf_aic_localization
import Theorems.hex_45.hex_de.Thm_LateralTheory_E_LocSHPf_henselian_of_aic
import Theorems.hex_4d.hex_b8.Thm_LateralTheory_E_LocSHPf_residue_algClosed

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
theorem _root_.solution : LateralTheory.E.ZarLocalPf.LocSH := by
  intro S _ hS p
  have hA := aic_localization S hS p.asIdeal.primeCompl (Localization.AtPrime p.asIdeal)
  have := residue_algClosed _ hA
  exact ⟨henselian_of_aic _ hA, inferInstance⟩
end LateralTheory.E.LocSHPf
