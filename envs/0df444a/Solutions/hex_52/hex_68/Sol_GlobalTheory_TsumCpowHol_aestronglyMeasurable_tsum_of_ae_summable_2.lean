-- Prove2me | solution 2 for GlobalTheory.TsumCpowHol.aestronglyMeasurable_tsum_of_ae_summable
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:00:38.470022+00:00
-- url     : https://prove2.me/submissions/101b079c-1683-4d8a-9753-6a47df7d8fc4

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
theorem solution {α ι : Type} [MeasurableSpace α] {μ : Measure α}
    [Countable ι] (g : ι → α → ℂ) (hg : ∀ i, AEStronglyMeasurable (g i) μ)
    (hs : ∀ᵐ x ∂μ, Summable (fun i => g i x)) :
    AEStronglyMeasurable (fun x => ∑' i, g i x) μ := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold AEStronglyMeasurable; first | fun_prop | continuity | measurability | simp_all | aesop)
