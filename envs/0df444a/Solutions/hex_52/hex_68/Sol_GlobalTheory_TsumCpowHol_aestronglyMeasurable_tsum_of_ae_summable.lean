-- Prove2me | solution 1 for GlobalTheory.TsumCpowHol.aestronglyMeasurable_tsum_of_ae_summable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:24:59.81693+00:00
-- url     : https://prove2.me/submissions/5bc6183a-e53b-4bc4-9719-9706b044e007

import Mathlib
import Definitions.hex_8d.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DirichletSeriesIntegralHolomorphic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology Metric
open GlobalTheory GlobalTheory.TsumCpowHol
namespace GlobalTheory.TsumCpowHol
theorem _root_.solution {α ι : Type} [MeasurableSpace α] {μ : Measure α}
    [Countable ι] (g : ι → α → ℂ) (hg : ∀ i, AEStronglyMeasurable (g i) μ)
    (hs : ∀ᵐ x ∂μ, Summable (fun i => g i x)) :
    AEStronglyMeasurable (fun x => ∑' i, g i x) μ :=
  aestronglyMeasurable_of_tendsto_ae (Filter.atTop : Filter (Finset ι))
    (f := fun F x => ∑ i ∈ F, g i x)
    (fun F => Finset.aestronglyMeasurable_fun_sum F (fun i _ => hg i))
    (hs.mono fun x hx => hx.hasSum)
end GlobalTheory.TsumCpowHol
