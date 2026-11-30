-- Prove2me | solution 1 for LateralTheory.E.LZProperCut.goal_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:14:36.170084+00:00
-- url     : https://prove2.me/submissions/e4ca95a1-0dcf-4e8f-85a0-f2754c356492

import Definitions.hex_1d.hex_cf.Def_Development_EtaleCohomology_EtaleSheaves_LineZeroCut
import Definitions.hex_66.hex_5f.Def_Development_EtaleCohomology_EtaleSheaves_LZProperCut
import Theorems.hex_c8.hex_03.Thm_LateralTheory_E_LZProperCut_noeth_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.t_E2Cut LateralTheory.E.LineZeroCut
open LateralTheory LateralTheory.E LateralTheory.E.LZProperCut
namespace LateralTheory.E.LZProperCut
theorem _root_.solution (hR : LZReduce) (hS : LZStein) (hH : LZHensFinite) (hP : LZPreimage) (hF : LZFibre) :
    LateralTheory.E.LineZeroCut.LZProper := by
  intro A _ _ _ X r hr hX
  by_contra hn
  obtain ⟨A', _, _, _, _, X', r', hr', hX', hn'⟩ := hR A r hr hX hn
  exact hn' (noeth_of hS hH hP hF A' r' hr' hX')
end LateralTheory.E.LZProperCut
