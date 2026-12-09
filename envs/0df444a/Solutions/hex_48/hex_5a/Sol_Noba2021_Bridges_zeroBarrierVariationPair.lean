-- Prove2me | solution 1 for Noba2021.Bridges.zeroBarrierVariationPair
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T13:34:21.829796+00:00
-- url     : https://prove2.me/submissions/c621c961-f0cc-448f-9882-68337f5fa014

import Mathlib
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution (Y : ℝ≥0 → ℝ) (x : ℝ)
    (hzero : Y 0 = 0)
    (hV : LocallyBoundedVariationOn Y univ)
    (hY : ∀ t, ContinuousWithinAt Y (Ici t) t) :
    let V := variationOnFromTo Y univ 0
    let L := fun t => (V t + Y t) / 2 + max x 0
    let R := fun t => (V t - Y t) / 2 + max (-x) 0
    Monotone L ∧ Monotone R ∧ 0 ≤ L 0 ∧ 0 ≤ R 0 ∧
      (∀ t, ContinuousWithinAt L (Ici t) t) ∧
      (∀ t, ContinuousWithinAt R (Ici t) t) ∧
      (∀ t, L t - R t = x + Y t) ∧ (∀ t, L t + R t = V t + |x|) := by
  dsimp only
  let V := variationOnFromTo Y univ 0
  have hm₁ : Monotone (V + Y) := by simpa [V] using variationOnFromTo.add_self_monotoneOn hV (mem_univ (0 : ℝ≥0))
  have hm₂ : Monotone (V - Y) := by simpa [V] using variationOnFromTo.sub_self_monotoneOn hV (mem_univ (0 : ℝ≥0))
  have hVr (t : ℝ≥0) : ContinuousWithinAt V (Ici t) t := by
    rw [← continuousWithinAt_Ioi_iff_Ici]
    have h := hY t
    rw [← continuousWithinAt_Ioi_iff_Ici] at h
    change Tendsto V (𝓝[>] t) (𝓝 (V t))
    simpa [V,dist_self] using variationOnFromTo.tendsto_right (s := univ) (l := Y t) (a := (0 : ℝ≥0)) (b := t)
      (mem_univ _) (mem_univ _) hV (by simpa using h.tendsto)
  have he : max x 0 - max (-x) 0 = x ∧ max x 0 + max (-x) 0 = |x| := by
    rcases le_or_gt 0 x with hx | hx
    · simp [max_eq_left hx,max_eq_right (neg_nonpos.mpr hx),abs_of_nonneg hx]
    · simp [max_eq_right hx.le,max_eq_left (neg_nonneg.mpr hx.le),abs_of_nonpos hx.le]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro s t hst
    exact add_le_add (div_le_div_of_nonneg_right (hm₁ hst) (show (0:ℝ) ≤ 2 by norm_num)) le_rfl
  · intro s t hst
    exact add_le_add (div_le_div_of_nonneg_right (hm₂ hst) (show (0:ℝ) ≤ 2 by norm_num)) le_rfl
  · simp [variationOnFromTo.self,hzero]
  · simp [variationOnFromTo.self,hzero]
  · intro t
    exact (((hVr t).add (hY t)).div_const _).add continuousWithinAt_const
  · intro t
    exact (((hVr t).sub (hY t)).div_const _).add continuousWithinAt_const
  · intro t; linarith [he.1]
  · intro t; linarith [he.2]
