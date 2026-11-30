-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.SteenPf.leaf_wa_of_aw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:48:47.7317+00:00
-- url     : https://prove2.me/submissions/fa4a9e01-c41a-410b-872e-32d4ceea4ab1

import Definitions.hex_67.hex_e6.Def_Development_EtaleCohomology_TateTwists_EtalePrismAlexanderWhitneyHomotopyOfRelations
import Definitions.hex_c0.hex_68.Def_Development_EtaleCohomology_TateTwists_LeafWaPf
import Theorems.hex_2d.hex_b7.Thm_LateralTheory_EtaleFoundations_SteenPf_WaPf_d_tau
import Theorems.hex_65.hex_16.Thm_LateralTheory_EtaleFoundations_SteenPf_WaPf_tau_bd
import Theorems.hex_e2.hex_1c.Thm_LateralTheory_EtaleFoundations_SteenPf_WaPf_wa_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory GlobalTheory.EtC
open LateralTheory.EtaleFoundations.SteenPf LateralTheory.EtaleFoundations.SteenPf.WaPf
namespace LateralTheory.EtaleFoundations.SteenPf
theorem _root_.solution (hAW : leaf_aw) : leaf_wa := by
  intro N
  rw [wa_eq, wa_eq, d_tau, hAW, tau_bd]
end LateralTheory.EtaleFoundations.SteenPf
