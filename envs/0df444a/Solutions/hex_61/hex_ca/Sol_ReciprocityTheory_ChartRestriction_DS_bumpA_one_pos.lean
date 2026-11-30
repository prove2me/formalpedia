-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.bumpA_one_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:45:31.01314+00:00
-- url     : https://prove2.me/submissions/1b7d8a08-3265-4eb8-ae41-987a497248aa

import Definitions.hex_08.hex_99.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_MeasurePreservingMulRight
import Definitions.hex_7a.hex_c2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_NormSubOneLeOfHsdA
import Theorems.hex_d7.hex_b5.Thm_ReciprocityTheory_ChartRestriction_DS_hsdA_one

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
theorem _root_.solution {δ : ℝ} (hδ : 0 < δ) : 0 < bumpA δ (1 : Matrix (Fin n) (Fin n) ℂ) := by
  unfold bumpA
  rw [hsdA_one, sub_zero]
  exact Real.smoothTransition.pos_of_pos hδ
end ReciprocityTheory.ChartRestriction.DS
