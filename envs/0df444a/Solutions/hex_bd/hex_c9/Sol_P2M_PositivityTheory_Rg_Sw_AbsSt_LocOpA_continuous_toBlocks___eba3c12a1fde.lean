-- Prove2me | solution 1 for P2M_PositivityTheory_Rg_Sw_AbsSt_LocOpA_continuous_toBlocks___eba3c12a1fde
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T03:55:32.077605+00:00
-- url     : https://prove2.me/submissions/f4d86eec-491c-40ee-8a4c-b7004526a88a

import Mathlib
import Definitions.hex_82.hex_fa.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_LocOpA
import Definitions.hex_69.hex_c1.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_LocOpB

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
open scoped NNReal ComplexOrder
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt PositivityTheory.Rg.Sw.AbsSt.LocOpA
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt
variable {n : ℕ}
namespace PositivityTheory.Rg.Sw.AbsSt.LocOpA
theorem _root_.solution : Continuous (fun M : M2 n => M.toBlocks₂₂) := continuous_pi fun i => continuous_pi fun j => continuous_apply_apply (Sum.inr i) (Sum.inr j)
end PositivityTheory.Rg.Sw.AbsSt.LocOpA
