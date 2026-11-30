-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.hasCompactSupport_bumpA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:52:09.491137+00:00
-- url     : https://prove2.me/submissions/89c52fde-1656-4649-bff9-fdc34173f7a4

import Definitions.hex_08.hex_99.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_MeasurePreservingMulRight
import Definitions.hex_7a.hex_c2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_NormSubOneLeOfHsdA
import Theorems.hex_e0.hex_f1.Thm_ReciprocityTheory_ChartRestriction_DS_norm_sub_one_le_of_hsdA
import Theorems.hex_6e.hex_8f.Thm_ReciprocityTheory_ChartRestriction_DS_tsupport_bumpA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory Topology
open scoped ContDiff
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {ε : Fin n → Bool} {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (δ : ℝ) : HasCompactSupport (bumpA (n := n) δ) := by
  haveI : ProperSpace (Matrix (Fin n) (Fin n) ℂ) := by
    first
    | infer_instance
    | exact (inferInstance : ProperSpace (Fin n → Fin n → ℂ))
    | exact FiniteDimensional.proper_real _
  have hsub : tsupport (bumpA (n := n) δ) ⊆ Metric.closedBall 1 (Real.sqrt δ) := by
    intro g hg
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact norm_sub_one_le_of_hsdA (tsupport_bumpA δ hg)
  exact (isCompact_closedBall 1 _).of_isClosed_subset (isClosed_tsupport _) hsub
end ReciprocityTheory.ChartRestriction.DS
