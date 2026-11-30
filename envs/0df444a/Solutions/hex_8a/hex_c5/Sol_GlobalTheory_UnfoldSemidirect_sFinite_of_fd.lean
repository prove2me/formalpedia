-- Prove2me | solution 1 for GlobalTheory.UnfoldSemidirect.sFinite_of_fd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:32:57.357669+00:00
-- url     : https://prove2.me/submissions/ecc09e7e-2ebd-4659-acdf-3a16329b54ea

import Mathlib
import Definitions.hex_7b.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalDomainIndicatorTsumOneStatement
import Definitions.hex_76.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalDomainUnfoldSubgroupStatement
import Definitions.hex_85.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnfoldingIntegralCountable

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped Pointwise
open GlobalTheory GlobalTheory.UnfoldSemidirect
namespace GlobalTheory.UnfoldSemidirect
theorem _root_.solution {X : Type} [Group X] [MeasurableSpace X] (μ : Measure X) (H : Subgroup X)
    (𝓕 : Set X) (hH : Countable H) (hL : ∀ g : X, Measurable (g * ·)) (hμ : μ.IsMulLeftInvariant)
    (h𝓕 : IsFundamentalDomain H 𝓕 μ) (hfin : μ 𝓕 ≠ ⊤) : SFinite μ := by
  haveI := hH; haveI := hμ
  haveI : MeasurableConstSMul H X := ⟨fun g => hL g.1⟩
  haveI : SMulInvariantMeasure H X μ := ⟨fun g s hs => by
    show μ ((fun x => (g : X) * x) ⁻¹' s) = μ s
    rw [← Measure.map_apply (hL g.1) hs, map_mul_left_eq_self]⟩
  haveI : ∀ g : H, IsFiniteMeasure (μ.restrict (g • 𝓕)) := fun g =>
    ⟨by rw [Measure.restrict_apply_univ, measure_smul]; exact hfin.lt_top⟩
  rw [← h𝓕.sum_restrict]
  infer_instance
end GlobalTheory.UnfoldSemidirect
