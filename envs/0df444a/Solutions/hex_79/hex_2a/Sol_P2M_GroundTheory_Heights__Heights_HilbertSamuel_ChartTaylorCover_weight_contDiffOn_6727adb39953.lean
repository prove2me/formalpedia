-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartTaylorCover_weight_contDiffOn_6727adb39953
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:16:04.790889+00:00
-- url     : https://prove2.me/submissions/d9f9dbf8-6b0b-45c5-aa48-d8e57c06ea16

import Mathlib
import Definitions.hex_a6.hex_96.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsChartCover
import Definitions.hex_fd.hex_e6.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PChartTaylorCover

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MeasureTheory Set Metric ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GroundTheory.Heights₂.Heights
open scoped ContDiff
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.ChartTaylorCover
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.ChartTaylorCover
theorem _root_.solution {D : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas D X}
    {L : HolLineBundle A} (W : Weight L) (j : Fin A.n) :
    ContDiffOn ℝ 2 (W.φ j ∘ (A.chart j).symm) (A.chart j).target :=
  ((W.smooth j j).of_le (by norm_cast : (2 : WithTop ℕ∞) ≤ ∞)).mono fun _ hy => ⟨hy, (A.chart j).map_target hy⟩
end GroundTheory.Heights₂.Heights.HilbertSamuel.ChartTaylorCover
