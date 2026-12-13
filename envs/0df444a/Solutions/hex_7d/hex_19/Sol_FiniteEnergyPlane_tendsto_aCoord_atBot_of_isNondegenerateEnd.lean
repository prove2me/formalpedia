-- Prove2me | solution 1 for FiniteEnergyPlane.tendsto_aCoord_atBot_of_isNondegenerateEnd
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-13T21:16:31.496777+00:00
-- url     : https://prove2.me/submissions/d0109439-dad3-4e6a-a03f-17b92ea6ed2c

import Definitions.hex_10.hex_9f.Def_FiniteEnergyPlane_Winding



namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

lemma t114e_cylEndAt_eq (z₀ w : ℂ) (hw : w ≠ z₀) :
    cylEndAt z₀ (-Real.log ‖w - z₀‖ / (2 * π)) (-(Complex.arg (w - z₀)) / (2 * π)) = w := by
  have hpos : 0 < ‖w - z₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hw)
  unfold cylEndAt cwLoop
  have h1 : Real.exp (-(2 * π * (-Real.log ‖w - z₀‖ / (2 * π)))) = ‖w - z₀‖ := by
    rw [show -(2 * π * (-Real.log ‖w - z₀‖ / (2 * π))) = Real.log ‖w - z₀‖ by
      field_simp]
    exact Real.exp_log hpos
  have h2 : (-(2 * π * (-(Complex.arg (w - z₀)) / (2 * π)) : ℝ) : ℂ) = (Complex.arg (w - z₀) : ℂ) := by
    push_cast; field_simp
  rw [h1, h2]
  have := Complex.norm_mul_exp_arg_mul_I (w - z₀)
  rw [this]; ring

/-- At a negative nondegenerate end, `aCoord ∘ u → -∞` at the puncture. -/
theorem tendsto_aCoord_atBot_of_isNondegenerateEnd_aux {n : ℕ} (H : V n → ℝ) (P : ReebOrbit H)
    (u : ℂ → V n) (z₀ : ℂ) (hnd : IsNondegenerateEnd H u (cylEndAt z₀) P (-1)) :
    Tendsto (fun w => aCoord H (u w)) (𝓝[≠] z₀) atBot := by
  obtain ⟨d, c, b, -, hA, -⟩ := hnd
  obtain ⟨s₀, hs₀⟩ := hA 1 one_pos
  have hT := P.T_pos
  rw [tendsto_atBot]
  intro M
  set s₁ : ℝ := max s₀ ((d + 1 - M) / P.T) with hs₁
  have hδ : 0 < Real.exp (-(2 * π * s₁)) := Real.exp_pos _
  have hmem : ball z₀ (Real.exp (-(2 * π * s₁))) \ {z₀} ∈ 𝓝[≠] z₀ :=
    diff_mem_nhdsWithin_compl (ball_mem_nhds _ hδ) _
  filter_upwards [hmem] with w hw
  have hwz : w ≠ z₀ := hw.2
  have hpos : 0 < ‖w - z₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hwz)
  have hlt : ‖w - z₀‖ < Real.exp (-(2 * π * s₁)) := by
    have := hw.1; rwa [mem_ball, dist_eq_norm] at this
  set s : ℝ := -Real.log ‖w - z₀‖ / (2 * π) with hs
  have hss : s₁ < s := by
    have hlog : Real.log ‖w - z₀‖ < -(2 * π * s₁) := by
      rw [Real.log_lt_iff_lt_exp hpos]; exact hlt
    rw [hs, lt_div_iff₀ (by positivity)]; linarith
  have hb := hs₀ s (le_trans (le_max_left _ _) hss.le) (-(Complex.arg (w - z₀)) / (2 * π))
  beta_reduce at hb
  rw [Real.norm_eq_abs] at hb
  have hE : endA H u (cylEndAt z₀) (s, -(Complex.arg (w - z₀)) / (2 * π)) = aCoord H (u w) := by
    simp only [endA]; rw [t114e_cylEndAt_eq z₀ w hwz]
  rw [hE] at hb
  have h1 := (abs_le.1 hb).2
  have h2 : (d + 1 - M) / P.T < s := lt_of_le_of_lt (le_max_right _ _) hss
  rw [div_lt_iff₀ hT] at h2
  nlinarith [h1, h2]

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

theorem solution {n : ℕ} (H : V n → ℝ) (P : ReebOrbit H)
    (u : ℂ → V n) (z₀ : ℂ) (hnd : IsNondegenerateEnd H u (cylEndAt z₀) P (-1)) :
    Tendsto (fun w => aCoord H (u w)) (𝓝[≠] z₀) atBot :=
  tendsto_aCoord_atBot_of_isNondegenerateEnd_aux H P u z₀ hnd
