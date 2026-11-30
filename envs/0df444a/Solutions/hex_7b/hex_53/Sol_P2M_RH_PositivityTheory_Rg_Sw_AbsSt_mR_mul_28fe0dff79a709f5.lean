-- Prove2me | solution 1 for P2M_RH_PositivityTheory_Rg_Sw_AbsSt_mR_mul_28fe0dff79a709f5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T04:10:37.347571+00:00
-- url     : https://prove2.me/submissions/df22a7e8-2ebc-4068-b2b6-ee7343630181

import Mathlib
import Definitions.hex_ba.hex_2d.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_TwistedScalarSection
import Definitions.hex_33.hex_b7.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_ContinuousOnTwistedSectionCompact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Set Filter Topology
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt
open PositivityTheory.Rg.Sw
namespace PositivityTheory.Rg.Sw.AbsSt
theorem _root_.solution {n : ℕ} (a b : GR n) : mR (a * b) = mR a * mR b := rfl
end PositivityTheory.Rg.Sw.AbsSt
