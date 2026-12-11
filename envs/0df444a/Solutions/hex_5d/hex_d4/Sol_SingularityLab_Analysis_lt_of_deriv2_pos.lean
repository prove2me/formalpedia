-- Prove2me | solution 1 for SingularityLab.Analysis.lt_of_deriv2_pos
-- status  : ACCEPTED   (prove)
-- author  : @He Wang
-- created : 2026-12-11T09:18:25.3622+00:00
-- url     : https://prove2.me/submissions/c58855e3-d0f7-4a69-86b9-33020b6e111d

import Mathlib


section




set_option linter.unusedSectionVars false

namespace SingularityLab.Analysis

open Set Filter Topology MeasureTheory intervalIntegral



/-- **Strict second-derivative test.** -/
private theorem __p2m_sourceProof_0cb16b1edd029459 {L L₁ : ℝ → ℝ} {δ c : ℝ} (hδ : 0 < δ)
    (hL : ∀ s ∈ Ioo (-δ) δ, HasDerivAt L (L₁ s) s) (h0 : L₁ 0 = 0) (hc : 0 < c)
    (hL₁ : HasDerivAt L₁ c 0) : ∃ ε > 0, ∀ s, s ≠ 0 → |s| < ε → L 0 < L s := by
  -- the slope of `L₁` at `0` tends to `c > 0`
  have hslope := hL₁.tendsto_slope_zero
  have hev : ∀ᶠ h in 𝓝[≠] (0 : ℝ), 0 < h⁻¹ • (L₁ (0 + h) - L₁ 0) :=
    hslope.eventually (lt_mem_nhds hc)
  obtain ⟨ε₁, hε₁, hb⟩ := Metric.mem_nhdsWithin_iff.1 hev
  set ε := min ε₁ δ
  have hε : 0 < ε := lt_min hε₁ hδ
  have hsign : ∀ s, s ≠ 0 → |s| < ε → 0 < s⁻¹ * L₁ s := fun s hs hsε => by
    have hsb : s ∈ Metric.ball (0 : ℝ) ε₁ := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
      exact hsε.trans_le (min_le_left _ _)
    have : 0 < s⁻¹ • (L₁ (0 + s) - L₁ 0) := hb ⟨hsb, hs⟩
    simpa [h0] using this
  have hcont : ∀ s ∈ Ioo (-δ) δ, ContinuousAt L s := fun s hs => (hL s hs).continuousAt
  refine ⟨ε, hε, fun s hs hsε => ?_⟩
  have hεδ : ε ≤ δ := min_le_right _ _
  rcases lt_or_gt_of_ne hs with hneg | hpos
  · -- `L` strictly decreasing on `[s, 0]`
    have hmono : StrictAntiOn L (Icc s 0) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc s 0) (fun x hx => (hcont x ?_).continuousWithinAt)
        fun x hx => ?_
      · rw [abs_lt] at hsε; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      · rw [interior_Icc] at hx
        have hxI : x ∈ Ioo (-δ) δ := by rw [abs_lt] at hsε; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
        rw [(hL x hxI).deriv]
        have h1 := hsign x hx.2.ne (by rw [abs_lt] at hsε ⊢; constructor <;> linarith [hx.1, hx.2])
        have hxneg : x⁻¹ < 0 := inv_lt_zero.2 hx.2
        nlinarith [mul_pos_iff.1 h1]
    exact hmono ⟨le_rfl, hneg.le⟩ ⟨hneg.le, le_rfl⟩ hneg
  · have hmono : StrictMonoOn L (Icc 0 s) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc 0 s) (fun x hx => (hcont x ?_).continuousWithinAt)
        fun x hx => ?_
      · rw [abs_lt] at hsε; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      · rw [interior_Icc] at hx
        have hxI : x ∈ Ioo (-δ) δ := by rw [abs_lt] at hsε; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
        rw [(hL x hxI).deriv]
        have h1 := hsign x hx.1.ne' (by rw [abs_lt] at hsε ⊢; constructor <;> linarith [hx.1, hx.2])
        have hxpos : 0 < x⁻¹ := inv_pos.2 hx.1
        rcases mul_pos_iff.1 h1 with h | h
        · exact h.2
        · linarith [h.1]
    exact hmono ⟨le_rfl, hpos.le⟩ ⟨hpos.le, le_rfl⟩ hpos



end SingularityLab.Analysis

end

-- The complete source proof above determines this closed type.
theorem solution : type_of% (@SingularityLab.Analysis.__p2m_sourceProof_0cb16b1edd029459) := @SingularityLab.Analysis.__p2m_sourceProof_0cb16b1edd029459
