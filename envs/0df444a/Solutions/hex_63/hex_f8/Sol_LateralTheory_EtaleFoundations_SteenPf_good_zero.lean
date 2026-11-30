-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.SteenPf.good_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:35:00.872751+00:00
-- url     : https://prove2.me/submissions/a80c8b5f-f304-4bc7-b247-e1c7c429c570

import Definitions.hex_83.hex_82.Def_Development_EtaleCohomology_TateTwists_PrismAlexanderWhitneySwapChainHomotopy
import Definitions.hex_67.hex_e6.Def_Development_EtaleCohomology_TateTwists_EtalePrismAlexanderWhitneyHomotopyOfRelations
import Theorems.hex_d6.hex_a7.Thm_LateralTheory_EtaleFoundations_SteenPf_deg_zero
import Theorems.hex_60.hex_f5.Thm_LateralTheory_EtaleFoundations_SteenPf_bd_zero
import Theorems.hex_1d.hex_f6.Thm_LateralTheory_EtaleFoundations_SteenPf_aw_zero_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.SteenPf
namespace LateralTheory.EtaleFoundations.SteenPf
theorem _root_.solution : Good 0 0 := by
  refine ⟨deg_zero, ?_⟩
  rw [aw_zero_eq, map_zero, sub_self, sub_zero, bd_zero]
end LateralTheory.EtaleFoundations.SteenPf
