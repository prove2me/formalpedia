-- Prove2me | solution 1 for Noba2021.Bridges.nonpositiveRightCashSlope
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T15:42:25.194723+00:00
-- url     : https://prove2.me/submissions/df27f460-3644-47b5-9554-f06c6670a32f

import Mathlib
open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false

theorem solution (f : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b))
    (d : ℝ → ℝ) (hd : ∀ t ∈ Ico a b, d t ≤ 0)
    (hD : ∀ t ∈ Ico a b, Tendsto (fun ε : ℝ => (f (t+ε)-f t)/ε) (𝓝[>] 0) (𝓝 (d t))) :
    f b ≤ f a := by
  have hder : ∀ t ∈ Ico a b, HasDerivWithinAt f (d t) (Ici t) t := by
    intro t ht
    rw [← hasDerivWithinAt_Ioi_iff_Ici, hasDerivWithinAt_iff_tendsto_slope]
    have hs : Ioi t \ {t} = Ioi t := by simp
    rw [hs]
    have hmap : Tendsto (fun y : ℝ => y - t) (𝓝[>] t) (𝓝[>] 0) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      · have : Tendsto (fun y : ℝ => y - t) (𝓝 t) (𝓝 (t - t)) :=
          (continuous_id.sub continuous_const).tendsto t
        simpa using this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with y hy
        simpa using hy
    refine ((hD t ht).comp hmap).congr' ?_
    filter_upwards with y
    simp [slope_def_field]
  have := image_le_of_deriv_right_le_deriv_boundary hf hder (B := fun _ => f a) (B' := fun _ => 0)
    le_rfl continuousOn_const (fun x _ => hasDerivWithinAt_const _ _ _) hd
  exact this ⟨hab, le_rfl⟩
