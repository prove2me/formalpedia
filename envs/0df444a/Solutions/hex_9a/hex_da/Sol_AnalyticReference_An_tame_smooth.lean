-- Prove2me | solution 1 for AnalyticReference.An.tame_smooth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T18:28:59.513038+00:00
-- url     : https://prove2.me/submissions/0b2fda09-85b7-4c91-8ea2-1d44c1444711

import Definitions.hex_01.hex_eb.Def_Development_WeilBound_CoreStatements_CentralCharts_ExistsPermFirst
import Definitions.hex_4a.hex_6d.Def_Development_WeilBound_CoreStatements_CentralCharts_SmoothOnOfTame
import Theorems.hex_0e.hex_60.Thm_AnalyticReference_An_exp_le_logR
import Theorems.hex_0d.hex_03.Thm_AnalyticReference_An_one_le_of_exp_le
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AnalyticReference AnalyticReference.An
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo Filter Topology Metric
variable {n : ℕ} {X : Type} [TopologicalSpace X]
namespace AnalyticReference.An
theorem _root_.solution (a : ℕ) {g : (Fin n → ℂ) → ℝ}
    (hg : ∀ t ∈ ball (0 : Fin n → ℂ) 1, ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g t) : Tame a g := by
  have hon : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g (ball 0 1) := fun t ht => (hg t ht).contDiffWithinAt
  have hK : IsCompact (closedBall (0 : Fin n → ℂ) (1 / 2)) := isCompact_closedBall _ _
  have hsub : closedBall (0 : Fin n → ℂ) (1 / 2) ⊆ ball 0 1 := closedBall_subset_ball (by norm_num)
  obtain ⟨B1, hB1⟩ := hK.exists_bound_of_continuousOn (hon.continuousOn.mono hsub)
  obtain ⟨B2, hB2⟩ := hK.exists_bound_of_continuousOn
    ((hon.continuousOn_fderiv_of_isOpen isOpen_ball (by exact_mod_cast le_top)).mono hsub)
  refine ⟨1 / 2, max (max B1 B2) 0, by norm_num, by norm_num, le_max_right _ _, fun t ht _ => ?_⟩
  have htK : t ∈ closedBall (0 : Fin n → ℂ) (1 / 2) := by
    rw [mem_closedBall, dist_zero_right]
    exact ht.le
  have hR := exp_le_logR a (t := t) (by linarith)
  obtain ⟨hR1, hL1⟩ := one_le_of_exp_le hR
  have hC : 0 ≤ max (max B1 B2) 0 := le_max_right _ _
  refine ⟨hg t (hsub htK), ?_, ?_⟩
  · have h1 := hB1 t htK
    rw [Real.norm_eq_abs] at h1
    calc |g t| ≤ max (max B1 B2) 0 := le_trans h1 (le_trans (le_max_left _ _) (le_max_left _ _))
      _ = max (max B1 B2) 0 * 1 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hL1 hC
  · have h1 := hB2 t htK
    have h2 : 1 ≤ logR a t ^ max (max B1 B2) 0 := Real.one_le_rpow hR1 hC
    have h3 : 1 ≤ Real.exp (logR a t / 2) := Real.one_le_exp (by linarith)
    calc ‖fderiv ℝ g t‖ ≤ max (max B1 B2) 0 :=
          le_trans h1 (le_trans (le_max_right _ _) (le_max_left _ _))
      _ = max (max B1 B2) 0 * 1 * 1 := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left h2 hC) h3 zero_le_one (by positivity)
end AnalyticReference.An
