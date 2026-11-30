-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.GlueC2.tendstoUniformlyOn_add_small
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:47:42.287179+00:00
-- url     : https://prove2.me/submissions/910e663d-ebc9-4b69-a24b-2f0617173136

import Mathlib
import Definitions.hex_d6.hex_3c.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegGlue
import Definitions.hex_4a.hex_b9.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegChartC
import Definitions.hex_3c.hex_fa.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailCut
import Definitions.hex_c4.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_RegularizedMaxC2ExampleRealLine
import Definitions.hex_d5.hex_0a.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_TendstoLocallyUniformlyOnOfNhds
import Definitions.hex_92.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularizationGlueC2Explicit
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open MeasureTheory Metric Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.AnForm.M.FinHolAtlas
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv GlobalTheory.CompanionTheory.Ar.Giv.GlueC2
open GroundTheory.Heights₂.Heights.AnalyticLimit (TendstoC2On)
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace GlobalTheory.CompanionTheory.Ar.Giv.GlueC2
theorem _root_.solution {V α : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {N : Set α} {g₀ : ℝ → α → V} {g : α → V} {l : Filter ℝ} {s : ℝ → ℝ} {q : α → V} {C : ℝ}
    (hq : ∀ z ∈ N, ‖q z‖ ≤ C) (hs : Tendsto s l (𝓝 0)) (h : TendstoUniformlyOn g₀ g l N) :
    TendstoUniformlyOn (fun t z => g₀ t z + s t • q z) g l N := by
  rw [Metric.tendstoUniformlyOn_iff] at h ⊢
  intro ε hε
  have hC : 0 < |C| + 1 := by positivity
  have hs' : ∀ᶠ t in l, |s t| < ε / 2 / (|C| + 1) := by
    have := hs.eventually (Metric.ball_mem_nhds (0 : ℝ) (div_pos (half_pos hε) hC))
    filter_upwards [this] with t ht
    simpa [Real.dist_eq] using ht
  filter_upwards [h (ε / 2) (half_pos hε), hs'] with t h1 h2 z hz
  have h3 := h1 z hz
  have h4 : ‖s t • q z‖ < ε / 2 := by
    rw [norm_smul, Real.norm_eq_abs]
    have hqz : ‖q z‖ ≤ |C| + 1 := (hq z hz).trans ((le_abs_self C).trans (by linarith))
    calc |s t| * ‖q z‖ ≤ |s t| * (|C| + 1) := by gcongr
      _ < ε / 2 / (|C| + 1) * (|C| + 1) := by gcongr
      _ = ε / 2 := by field_simp
  calc dist (g z) (g₀ t z + s t • q z) ≤ dist (g z) (g₀ t z) + dist (g₀ t z) (g₀ t z + s t • q z) :=
        dist_triangle _ _ _
    _ = dist (g z) (g₀ t z) + ‖s t • q z‖ := by simp [dist_eq_norm]
    _ < ε := by linarith
end GlobalTheory.CompanionTheory.Ar.Giv.GlueC2
