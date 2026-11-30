-- Prove2me | solution 1 for P2M_ReciprocityTheory_AnForm_P_fsPot_chart__d3e5fdd5c6a3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T09:42:36.770797+00:00
-- url     : https://prove2.me/submissions/0efa0373-91da-4c1c-8615-b7ce49672a71

import Definitions.hex_fc.hex_39.Def_ReciprocityTheory_AnalyticForms_LeviForms_ProjectiveLineSecondChartSymmOfNe
import Definitions.hex_17.hex_85.Def_ReciprocityTheory_AnalyticForms_LeviForms_ProjLineChartTarget
import Theorems.hex_5b.hex_0c.Thm_ReciprocityTheory_AnForm_M_fsPot_chart
import Theorems.hex_d9.hex_a7.Thm_ReciprocityTheory_AnForm_P_fsGk_one
import Theorems.hex_a0.hex_ea.Thm_ReciprocityTheory_AnForm_P_fsGk_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.P.fsGk_one
attribute [local simp] ReciprocityTheory.AnForm.P.fsGk_zero



set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.P
open MeasureTheory ReciprocityTheory.AnForm.M FinHolAtlas Filter Topology
open scoped ContDiff
noncomputable section
namespace ReciprocityTheory.AnForm.P
theorem _root_.solution (x : OnePoint ℂ) (j : Fin 2) : ∃ k : Fin 2,
    (∀ w, fsPot.φ x ((p1.chart j).symm w) = fsGk k (fsQ w)) ∧
    ∀ w ∈ (p1.chart j).target ∩ (p1.chart j).symm ⁻¹' fsPot.U x, k = 1 → w 0 ≠ 0 := by
  rcases fsPot_chart x j with h | ⟨h, hs⟩
  · exact ⟨0, fun w => by rw [fsGk_zero]; exact congrFun h w, fun w _ h1 => absurd h1 (by decide)⟩
  · exact ⟨1, fun w => by rw [fsGk_one]; exact congrFun h w, fun w hw _ => hs w hw⟩
end ReciprocityTheory.AnForm.P
