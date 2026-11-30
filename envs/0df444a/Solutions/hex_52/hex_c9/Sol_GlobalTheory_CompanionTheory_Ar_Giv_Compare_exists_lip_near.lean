-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.Compare.exists_lip_near
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:41:52.303563+00:00
-- url     : https://prove2.me/submissions/0ca83b39-978c-4f40-93e9-41d1c16dae2f

import Mathlib
import Definitions.hex_d6.hex_3c.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegGlue
import Definitions.hex_4a.hex_b9.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegChartC
import Definitions.hex_3c.hex_fa.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailCut
import Definitions.hex_75.hex_85.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GluedLocalRegularizationsOnAtlas

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Metric Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.AnForm.M.FinHolAtlas
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
open GlobalTheory.CompanionTheory.Ar.Giv.Compare
open ReciprocityTheory.AnForm.P.RegularChartScaling
namespace GlobalTheory.CompanionTheory.Ar.Giv.Compare
theorem _root_.solution {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {Ω Z : Set E} {F : E → G} (hΩ : IsOpen Ω)
    (hZ : IsCompact Z) (hZΩ : Z ⊆ Ω) (hF : ContDiffOn ℝ 1 F Ω) :
    ∃ r L : ℝ, 0 < r ∧ 0 ≤ L ∧ ∀ z ∈ Z, ∀ w ∈ closedBall z r,
      w ∈ Ω ∧ ‖F w - F z‖ ≤ L * ‖w - z‖ := by
  obtain ⟨δ, hδ, hsub⟩ := hZ.exists_cthickening_subset_open hΩ hZΩ
  have hK : IsCompact (cthickening δ Z) := hZ.cthickening
  have hcont : ContinuousOn (fderiv ℝ F) (cthickening δ Z) :=
    (hF.continuousOn_fderiv_of_isOpen hΩ le_rfl).mono hsub
  obtain ⟨L, hL⟩ := hK.exists_bound_of_continuousOn hcont
  refine ⟨δ, max L 0, hδ, le_max_right _ _, fun z hz w hw => ?_⟩
  have hball : closedBall z δ ⊆ cthickening δ Z := closedBall_subset_cthickening hz δ
  refine ⟨hsub (hball hw), ?_⟩
  exact (convex_closedBall z δ).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := F)
    (fun x hx => (hF.contDiffAt (hΩ.mem_nhds (hsub (hball hx)))).differentiableAt (by norm_num))
    (fun x hx => (hL x (hball hx)).trans (le_max_left _ _)) (mem_closedBall_self hδ.le) hw
end GlobalTheory.CompanionTheory.Ar.Giv.Compare
