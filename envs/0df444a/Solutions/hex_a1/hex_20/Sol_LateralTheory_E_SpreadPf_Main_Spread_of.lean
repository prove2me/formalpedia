-- Prove2me | solution 1 for LateralTheory.E.SpreadPf.Main.Spread_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T17:30:01.031682+00:00
-- url     : https://prove2.me/submissions/cc5b3651-4583-4931-88ac-2f8911e08831

import Definitions.hex_90.hex_dc.Def_Development_EtaleCohomology_EtaleSheaves_EtaleSpreading_FPProof
import Definitions.hex_27.hex_51.Def_Development_EtaleCohomology_EtaleSheaves_EtaleSpreading_SpreadOf
import Theorems.hex_5d.hex_6e.Thm_LateralTheory_E_SpreadPf_Cut_Spread_of
import Theorems.hex_fc.hex_d6.Thm_LateralTheory_E_SpreadPf_FPProof_finite_presentation_ring_maps_pre_ind_spread
import Theorems.hex_1d.hex_5f.Thm_LateralTheory_E_SpreadPf_Spread_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.E LateralTheory.E.SpreadPf LateralTheory.E.SpreadPf.Main
namespace LateralTheory.E.SpreadPf.Main
theorem _root_.solution (hS : LateralTheory.E.SpreadPf.Cut.EtStage) : LateralTheory.E.DescendPf.Spread :=
  LateralTheory.E.SpreadPf.Cut.Spread_of LateralTheory.E.SpreadPf.FPProof.finite_presentation_ring_maps_pre_ind_spread hS
end LateralTheory.E.SpreadPf.Main
