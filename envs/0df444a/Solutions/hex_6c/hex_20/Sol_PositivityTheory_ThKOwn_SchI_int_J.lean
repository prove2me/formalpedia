-- Prove2me | solution 1 for PositivityTheory.ThKOwn.SchI.int_J
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-24T06:07:40.944592+00:00
-- url     : https://prove2.me/submissions/3e8e45bc-6eac-44d6-b345-52ab0f49bbfa

import Mathlib
import Definitions.hex_7f.hex_57.Def_Development_WeilBound_ThetaLifts_SchwartzMoments_JetApply
import Theorems.hex_28.hex_0d.Thm_PositivityTheory_ThKOwn_SchI_J_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKOwn
open PositivityTheory.ThKOwn.SchI
open scoped ContDiff NNReal BoundedContinuousFunction
open MeasureTheory Filter Topology
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {α : Type} [TopologicalSpace α] [SecondCountableTopology α] [MeasurableSpace α] [BorelSpace α] {μ : Measure α}
  {G : α → SchwartzMap V ℂ} (hG : Continuous G) (hI : ∀ k j : ℕ, Integrable (fun a => SchwartzMap.seminorm ℂ k j (G a)) μ)
include hG hI
namespace PositivityTheory.ThKOwn.SchI
theorem _root_.solution (k j : ℕ) : Integrable (fun a => J k j (G a)) μ := by
  refine Integrable.mono' (hI k j) ((J k j).continuous.comp hG).aestronglyMeasurable
    (Filter.Eventually.of_forall fun a => le_of_eq ?_)
  rw [J_apply, norm_jet]
end PositivityTheory.ThKOwn.SchI
