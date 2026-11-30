-- Prove2me | solution 1 for LateralTheory.E.MonicSplitsPf.MonicSplits_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:03:36.103854+00:00
-- url     : https://prove2.me/submissions/fc19c887-72aa-4967-a61c-2050b1757de0

import Definitions.hex_dc.hex_54.Def_Development_EtaleCohomology_EtaleSheaves_HensCut
import Definitions.hex_f5.hex_50.Def_Development_EtaleCohomology_EtaleSheaves_MonicSplitsPf
import Theorems.hex_7e.hex_26.Thm_LateralTheory_E_MonicSplitsPf_selfDualLattice_projection_mem_of_unit_length

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open LateralTheory LateralTheory.E LateralTheory.E.MonicSplitsPf
namespace LateralTheory.E.MonicSplitsPf
theorem _root_.solution : LateralTheory.E.HensCut.MonicSplits := by
  intro R _ _ hA p hp
  exact selfDualLattice_projection_mem_of_unit_length R hA p.natDegree p hp rfl
end LateralTheory.E.MonicSplitsPf
