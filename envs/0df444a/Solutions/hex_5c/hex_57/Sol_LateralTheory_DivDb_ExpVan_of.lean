-- Prove2me | solution 1 for LateralTheory.DivDb.ExpVan_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T18:57:39.217388+00:00
-- url     : https://prove2.me/submissions/bb3da3cd-0d66-4e9a-8839-e6af509e906e

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_ea.hex_e2.Def_Development_EtaleCohomology_DivisorCycles_ExpVanPf
import Theorems.hex_fe.hex_03.Thm_LateralTheory_DivDb_ExpVanPf_coeff_F

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.AutomorphicGaloisHodgeTate.Div
open LateralTheory LateralTheory.DivDb
namespace LateralTheory.DivDb
theorem _root_.solution (hT : TanField) : ExpVan := by
  intro C _ _ N S Y hY f hf
  ext k
  have h := ExpVanPf.coeff_F hT S Y hY k f hf
  rw [map_zero]; exact h
end LateralTheory.DivDb
