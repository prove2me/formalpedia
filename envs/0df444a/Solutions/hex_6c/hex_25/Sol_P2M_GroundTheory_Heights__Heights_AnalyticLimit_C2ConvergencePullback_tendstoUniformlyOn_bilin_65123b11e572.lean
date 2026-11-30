-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_AnalyticLimit_C2ConvergencePullback_tendstoUniformlyOn_bilin_65123b11e572
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:35:46.510443+00:00
-- url     : https://prove2.me/submissions/e54c67d8-0264-4e14-b050-643e79141f35

import Mathlib
import Definitions.hex_1f.hex_21.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StatementsPullback
import Definitions.hex_d5.hex_0a.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_TendstoLocallyUniformlyOnOfNhds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open Filter Topology Set ContinuousLinearMap
open scoped ContDiff
open ReciprocityTheory.AnForm.M (FinHolAtlas HoloMap)
noncomputable section
open GroundTheory.Heights₂.Heights.AnalyticLimit.C2ConvergencePullback
namespace GroundTheory.Heights₂.Heights.AnalyticLimit.C2ConvergencePullback
theorem _root_.solution {α ι P Q R : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [NormedAddCommGroup R] [NormedSpace ℝ R]
    (β : P →L[ℝ] Q →L[ℝ] R) {F : ι → α → P} {G : α → P} {p : Filter ι} {S : Set α}
    (h : TendstoUniformlyOn F G p S) (b : α → Q) (M : ℝ) (hb : ∀ y ∈ S, ‖b y‖ ≤ M) :
    TendstoUniformlyOn (fun t y => β (F t y) (b y)) (fun y => β (G y) (b y)) p S := by
  rw [Metric.tendstoUniformlyOn_iff] at h ⊢
  intro ε hε
  have hβ : ‖β‖ + 1 ≠ 0 := by positivity
  have hM : |M| + 1 ≠ 0 := by positivity
  have hC : 0 < (‖β‖ + 1) * (|M| + 1) := by positivity
  filter_upwards [h (ε / ((‖β‖ + 1) * (|M| + 1))) (div_pos hε hC)] with t ht y hy
  have h1 := ht y hy
  rw [dist_eq_norm] at h1
  have hby : ‖b y‖ ≤ |M| + 1 := (hb y hy).trans ((le_abs_self M).trans (by linarith))
  have heq : β (G y) (b y) - β (F t y) (b y) = β (G y - F t y) (b y) := by
    rw [map_sub, sub_apply]
  rw [dist_eq_norm, heq]
  calc ‖β (G y - F t y) (b y)‖ ≤ ‖β‖ * ‖G y - F t y‖ * ‖b y‖ := β.le_opNorm₂ _ _
    _ ≤ (‖β‖ + 1) * ‖G y - F t y‖ * (|M| + 1) := by gcongr; linarith
    _ < (‖β‖ + 1) * (ε / ((‖β‖ + 1) * (|M| + 1))) * (|M| + 1) := by gcongr
    _ = ε := by field_simp
end GroundTheory.Heights₂.Heights.AnalyticLimit.C2ConvergencePullback
