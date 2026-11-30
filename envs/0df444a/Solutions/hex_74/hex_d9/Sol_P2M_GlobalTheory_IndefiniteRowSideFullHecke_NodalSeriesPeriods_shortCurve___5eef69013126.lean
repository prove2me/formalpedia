-- Prove2me | solution 1 for P2M_GlobalTheory_IndefiniteRowSideFullHecke_NodalSeriesPeriods_shortCurve___5eef69013126
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T17:14:51.330614+00:00
-- url     : https://prove2.me/submissions/86a129bb-8ac7-4fd6-812d-8f5a3e1ba02e

import Mathlib
import Definitions.hex_22.hex_f3.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_NodalSeriesPeriods

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.NodalSeriesPeriods
namespace GlobalTheory.IndefiniteRowSideFullHecke.NodalSeriesPeriods
theorem _root_.solution {K : Type} [Field K] [CharZero K] (a b : K) :
    (shortCurve a b).Δ = a ^ 3 - 27 * b ^ 2 := by
  simp only [shortCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring
end GlobalTheory.IndefiniteRowSideFullHecke.NodalSeriesPeriods
