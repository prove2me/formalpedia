-- Prove2me | solution 1 for PositivityTheory.Rg.Rsw.L.LCfRel.contOn_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T23:38:54.154225+00:00
-- url     : https://prove2.me/submissions/1f515758-4239-4494-a7f4-09e5fba4c542

import Mathlib
import Definitions.hex_2f.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LCfRelA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Metric Complex
open scoped Topology NNReal ENNReal Real
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.L.LCfRel
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
namespace PositivityTheory.Rg.Rsw.L.LCfRel
theorem _root_.solution (ν : Measure X) [IsFiniteMeasure ν] (F : ℂ → X → ℂ) {s : Set ℂ}
    (hF : ContinuousOn (fun p : ℂ × X => F p.1 p.2) (s ×ˢ Set.univ)) {M : ℝ} (hM : ∀ z ∈ s, ∀ x, ‖F z x‖ ≤ M) :
    ContinuousOn (fun z => ∫ x, F z x ∂ν) s := by
  refine continuousOn_of_dominated (bound := fun _ => M) (fun z hz => ?_) (fun z hz => ae_of_all _ (hM z hz))
    (integrable_const M) (ae_of_all _ fun x => ?_)
  · exact (hF.comp_continuous (continuous_const.prodMk continuous_id) fun x => ⟨hz, Set.mem_univ _⟩).aestronglyMeasurable
  · exact hF.comp (continuous_id.prodMk continuous_const).continuousOn fun z hz => ⟨hz, Set.mem_univ _⟩
end PositivityTheory.Rg.Rsw.L.LCfRel
