-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.HSt.lt2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:11:35.640012+00:00
-- url     : https://prove2.me/submissions/cd452cc1-32f7-4bcb-a80d-29d79798c446

import Definitions.hex_cc.hex_87.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_RhoPSmul
import Definitions.hex_fb.hex_b4.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_LamTrace
import Theorems.hex_6c.hex_3c.Thm_PositivityTheory_Rg_Sw_HSt_CompactCayleyBlocks_lt2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped ContDiff
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.HSt
namespace PositivityTheory.Rg.Sw.HSt
theorem _root_.solution : MultiplicityOneTestOperators := CompactCayleyBlocks.lt2
end PositivityTheory.Rg.Sw.HSt
