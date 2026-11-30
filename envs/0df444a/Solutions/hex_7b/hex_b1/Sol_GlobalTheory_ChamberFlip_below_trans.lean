-- Prove2me | solution 1 for GlobalTheory.ChamberFlip.below_trans
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T09:58:27.153079+00:00
-- url     : https://prove2.me/submissions/772c3db6-30c1-48fc-9d18-4edeb1193a6c

import Definitions.hex_d0.hex_4d.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_InverseChamberMap
import Definitions.hex_cc.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRootInvolutionParabolic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Chamber
open scoped InnerProductSpace ContDiff Classical
noncomputable section
open GlobalTheory GlobalTheory.ChamberFlip
open Finset GlobalTheory.Chamber
variable {k : ℕ}
namespace GlobalTheory.ChamberFlip
theorem _root_.solution {a b c : SV k} (h : Below a b) (h' : Below b c) : Below a c :=
  fun i hi => (h' i (h i hi ▸ hi)).trans (h i hi)
end GlobalTheory.ChamberFlip
