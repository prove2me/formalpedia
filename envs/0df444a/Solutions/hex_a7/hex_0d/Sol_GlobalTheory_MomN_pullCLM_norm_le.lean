-- Prove2me | solution 1 for GlobalTheory.MomN.pullCLM_norm_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T13:03:07.231669+00:00
-- url     : https://prove2.me/submissions/4cd26079-a6a3-4144-b7a3-66b348c2ba64

import Mathlib
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_e2.hex_da.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_JetsAreBoundedMeasureMomentsPadicIntMatrixChange

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.MomOne GlobalTheory.MomN PowerSeries
open scoped ComplexConjugate
noncomputable section
open GlobalTheory GlobalTheory.MomN
namespace GlobalTheory.MomN
theorem _root_.solution {q : ℕ} [Fact q.Prime] {X Y : Type} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y]
    [CompactSpace Y] (A : C(X, Y)) : ‖(pullCLM (q := q) A)‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _
end GlobalTheory.MomN
