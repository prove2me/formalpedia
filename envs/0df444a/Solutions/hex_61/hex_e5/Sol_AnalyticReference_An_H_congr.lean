-- Prove2me | solution 1 for AnalyticReference.An.H.congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T15:22:05.128564+00:00
-- url     : https://prove2.me/submissions/4c838d94-2d56-420c-9454-4f2d1cafe97b

import Definitions.hex_f1.hex_23.Def_Development_WeilBound_CoreStatements_CentralCharts_PshAt0
import Definitions.hex_55.hex_a3.Def_Development_WeilBound_CoreStatements_CentralCharts_ContDiffAtLogNorm
import Theorems.hex_55.hex_c1.Thm_AnalyticReference_An_H_isOpen_off
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AnalyticReference AnalyticReference.An AnalyticReference.An.H
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.CompanionTheory.Ar Filter Topology
variable {n a : ℕ} {f g : (Fin n → ℂ) → ℝ}
namespace AnalyticReference.An.H
theorem _root_.solution (hf : Tame a f) (h : ∀ᶠ t in 𝓝 (0 : Fin n → ℂ), (∀ i : Fin n, (i : ℕ) < a → t i ≠ 0) → g t = f t) :
    Tame a g := by
  obtain ⟨ε, C, hε, hε1, hC, hf⟩ := hf
  obtain ⟨δ, hδ, hδh⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨min ε δ, C, lt_min hε hδ, (min_le_left _ _).trans hε1, hC, ?_⟩
  intro t ht hoff
  obtain ⟨hfc, hf1, hf2⟩ := hf t (lt_of_lt_of_le ht (min_le_left _ _)) hoff
  have hev : g =ᶠ[𝓝 t] f := by
    have hU : IsOpen (Metric.ball (0 : Fin n → ℂ) δ ∩ {t : Fin n → ℂ | ∀ i : Fin n, (i : ℕ) < a → t i ≠ 0}) :=
      Metric.isOpen_ball.inter (isOpen_off n a)
    have htU : t ∈ Metric.ball (0 : Fin n → ℂ) δ ∩ {t : Fin n → ℂ | ∀ i : Fin n, (i : ℕ) < a → t i ≠ 0} := by
      refine ⟨?_, hoff⟩
      rw [Metric.mem_ball, dist_zero_right]
      exact lt_of_lt_of_le ht (min_le_right _ _)
    filter_upwards [hU.mem_nhds htU] with y hy
    exact hδh hy.1 hy.2
  refine ⟨hfc.congr_of_eventuallyEq hev, ?_, ?_⟩
  · rw [hev.eq_of_nhds]
    exact hf1
  · rw [hev.fderiv_eq]
    exact hf2
end AnalyticReference.An.H
