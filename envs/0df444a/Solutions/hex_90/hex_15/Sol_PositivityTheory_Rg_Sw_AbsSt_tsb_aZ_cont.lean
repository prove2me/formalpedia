-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.AbsSt.tsb_aZ_cont
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:33:38.32552+00:00
-- url     : https://prove2.me/submissions/f9f00a61-81e7-4f93-a7e3-bafc3af38de7

import Mathlib
import Definitions.hex_ba.hex_2d.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_TwistedScalarSection
import Definitions.hex_8f.hex_00.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_DifferentiableSecondCayleyBlockDilation
import Theorems.hex_3b.hex_0a.Thm_PositivityTheory_Rg_Sw_AbsSt_tsb_aZ_diff
import Theorems.hex_df.hex_fc.Thm_GlobalTheory_Doubling_IsRightSmooth_continuous


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Set Filter Topology
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt
open PositivityTheory.Rg.Sw
namespace PositivityTheory.Rg.Sw.AbsSt
theorem _root_.solution {n : ℕ} (X : Fin n → ℝ) : Continuous (fun z => aZ X z) :=
  continuous_pi fun i => continuous_pi fun j => (tsb_aZ_diff X i j).continuous
end PositivityTheory.Rg.Sw.AbsSt
