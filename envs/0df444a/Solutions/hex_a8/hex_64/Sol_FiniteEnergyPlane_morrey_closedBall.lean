-- Prove2me | solution 1 for FiniteEnergyPlane.morrey_closedBall
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-11-29T20:35:33.837116+00:00
-- url     : https://prove2.me/submissions/fb2f96df-d09a-4821-a706-06ac688a2b96

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Theorems.hex_e6.hex_04.Thm_FiniteEnergyPlane_lintegral_ball_inter_enorm_sub_le
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp



/-! `morrey_closedBall`: averaging the oscillation estimate over balls inside the disk. -/
namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal Real

/-- A ball of radius `r/8` inside the disk and within distance `r` of both `x` and `y`. -/
theorem rk1_ball_sub {x y : ℂ} (hx : x ∈ closedBall (0 : ℂ) 1) (hy : y ∈ closedBall (0 : ℂ) 1)
    {r : ℝ} (hr : r = dist x y) (hr0 : 0 < r) :
    ball (((1 - r / 4 : ℝ) : ℂ) * ((x + y) / 2)) (r / 8) ⊆ ball x r ∩ ball 0 1 ∧
      ball (((1 - r / 4 : ℝ) : ℂ) * ((x + y) / 2)) (r / 8) ⊆ ball y r ∩ ball 0 1 := by
  rw [mem_closedBall_zero_iff] at hx hy
  set m : ℂ := (x + y) / 2 with hm
  have hm1 : ‖m‖ ≤ 1 := by
    rw [hm, norm_div, Complex.norm_two]
    linarith [norm_add_le x y]
  have hr2 : r ≤ 2 := by
    rw [hr, dist_eq_norm]; linarith [norm_sub_le x y]
  set z₀ : ℂ := ((1 - r / 4 : ℝ) : ℂ) * m with hz₀
  have hz₀n : ‖z₀‖ ≤ 1 - r / 4 := by
    rw [hz₀, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    nlinarith [norm_nonneg m]
  have hz₀m : ‖z₀ - m‖ ≤ r / 4 := by
    have : z₀ - m = (-(r / 4 : ℝ) : ℂ) * m := by rw [hz₀]; push_cast; ring
    rw [this, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    nlinarith [norm_nonneg m]
  have hmx : ‖m - x‖ = r / 2 := by
    have : m - x = (y - x) / 2 := by rw [hm]; ring
    rw [this, norm_div, Complex.norm_two, hr, dist_eq_norm, norm_sub_rev]
  have hmy : ‖m - y‖ = r / 2 := by
    have : m - y = (x - y) / 2 := by rw [hm]; ring
    rw [this, norm_div, Complex.norm_two, hr, dist_eq_norm]
  have hin : ∀ w ∈ ball z₀ (r / 8), w ∈ ball (0 : ℂ) 1 := by
    intro w hw
    rw [mem_ball, dist_eq_norm] at hw
    rw [mem_ball_zero_iff]
    have : ‖w‖ ≤ ‖w - z₀‖ + ‖z₀‖ := by
      have := norm_add_le (w - z₀) z₀; rwa [sub_add_cancel] at this
    linarith
  have hnear : ∀ a : ℂ, ‖m - a‖ = r / 2 → ∀ w ∈ ball z₀ (r / 8), w ∈ ball a r := by
    intro a ha w hw
    rw [mem_ball, dist_eq_norm] at hw ⊢
    have : ‖w - a‖ ≤ ‖w - z₀‖ + ‖z₀ - m‖ + ‖m - a‖ := by
      have h1 := norm_add_le (w - z₀) (z₀ - m)
      have h2 := norm_add_le ((w - z₀) + (z₀ - m)) (m - a)
      have e : (w - z₀) + (z₀ - m) + (m - a) = w - a := by ring
      rw [e] at h2; linarith
    linarith
  exact ⟨fun w hw => ⟨hnear x hmx w hw, hin w hw⟩, fun w hw => ⟨hnear y hmy w hw, hin w hw⟩⟩

theorem rk1_main (p : ℝ) (hp : 2 < p) :
    ∃ C : ℝ≥0, ∀ u : ℂ → ℂ, ContDiffOn ℝ 1 u (closedBall 0 1) →
      ∀ x ∈ closedBall (0 : ℂ) 1, ∀ y ∈ closedBall (0 : ℂ) 1,
        ENNReal.ofReal ‖u x - u y‖ ≤
            C * (eLpNorm u (ENNReal.ofReal p) (volume.restrict (ball 0 1)) +
              eLpNorm (fun z => fderiv ℝ u z) (ENNReal.ofReal p) (volume.restrict (ball 0 1))) *
              ENNReal.ofReal (dist x y ^ (1 - 2 / p)) ∧
          ENNReal.ofReal ‖u x‖ ≤
            C * (eLpNorm u (ENNReal.ofReal p) (volume.restrict (ball 0 1)) +
              eLpNorm (fun z => fderiv ℝ u z) (ENNReal.ofReal p) (volume.restrict (ball 0 1))) := by
  obtain ⟨C₀, hC₀⟩ := lintegral_ball_inter_enorm_sub_le p hp
  have hπ : (NNReal.pi : ℝ≥0∞) = ENNReal.ofReal π := by
    rw [← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]
  have hπ0 : (NNReal.pi : ℝ≥0∞) ≠ 0 := by simp [NNReal.pi_ne_zero]
  have hπt : (NNReal.pi : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  set α : ℝ := 1 - 2 / p with hα
  set β : ℝ := 1 - 1 / p with hβ
  -- Hölder constant
  set C₁ : ℝ≥0 := 128 * C₀ / NNReal.pi with hC₁
  -- sup constant
  set K : ℝ≥0∞ := ENNReal.ofReal (π ^ β) + C₀ * ENNReal.ofReal (2 ^ (3 - 2 / p)) with hK
  have hKt : K ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top,
    ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top⟩
  set C₂ : ℝ≥0 := (K / NNReal.pi).toNNReal with hC₂
  have hC₂c : (C₂ : ℝ≥0∞) = K / NNReal.pi :=
    ENNReal.coe_toNNReal (ENNReal.div_ne_top hKt hπ0)
  refine ⟨max C₁ C₂, fun u hu x hx y hy => ?_⟩
  set L := eLpNorm u (ENNReal.ofReal p) (volume.restrict (ball 0 1)) with hL
  set N := eLpNorm (fun z => fderiv ℝ u z) (ENNReal.ofReal p) (volume.restrict (ball 0 1))
    with hN
  have hcont : ∀ a : ℂ, ContinuousOn (fun w => ‖u w - u a‖ₑ) (closedBall 0 1) := fun a =>
    (hu.continuousOn.sub continuousOn_const).enorm
  refine ⟨?_, ?_⟩
  · -- Hölder bound
    rw [ofReal_norm]
    rcases eq_or_ne x y with rfl | hxy
    · simp
    set r := dist x y with hr
    have hr0 : 0 < r := dist_pos.2 hxy
    obtain ⟨hWx, hWy⟩ := rk1_ball_sub hx hy hr hr0
    set W := ball (((1 - r / 4 : ℝ) : ℂ) * ((x + y) / 2)) (r / 8) with hW
    have hWD : W ⊆ closedBall 0 1 := fun w hw => ball_subset_closedBall (hWx hw).2
    have hVol : volume W = ENNReal.ofReal (r / 8) ^ 2 * NNReal.pi := Complex.volume_ball _ _
    have hV0 : volume W ≠ 0 := by
      rw [hVol]; exact mul_ne_zero (pow_ne_zero _ (by simp; linarith)) hπ0
    have hVt : volume W ≠ ⊤ := measure_ball_lt_top.ne
    have hint : ‖u x - u y‖ₑ * volume W ≤ 2 * C₀ * ENNReal.ofReal (r ^ (3 - 2 / p)) * N := by
      rw [← setLIntegral_const]
      calc ∫⁻ _ in W, ‖u x - u y‖ₑ
          ≤ ∫⁻ w in W, (‖u w - u x‖ₑ + ‖u w - u y‖ₑ) := by
            refine lintegral_mono fun w => ?_
            have e : u x - u y = (u w - u y) - (u w - u x) := by ring
            rw [e, add_comm]; exact enorm_sub_le
        _ = (∫⁻ w in W, ‖u w - u x‖ₑ) + ∫⁻ w in W, ‖u w - u y‖ₑ :=
            lintegral_add_left' (μ := volume.restrict W)
              (((hcont x).mono hWD).aemeasurable (μ := volume) measurableSet_ball)
              (fun w => ‖u w - u y‖ₑ)
        _ ≤ (∫⁻ w in ball x r ∩ ball 0 1, ‖u w - u x‖ₑ) +
              ∫⁻ w in ball y r ∩ ball 0 1, ‖u w - u y‖ₑ :=
            add_le_add (lintegral_mono_set hWx) (lintegral_mono_set hWy)
        _ ≤ C₀ * ENNReal.ofReal (r ^ (3 - 2 / p)) * N +
              C₀ * ENNReal.ofReal (r ^ (3 - 2 / p)) * N := by
            exact add_le_add (hC₀ u hu x hx r hr0) (hC₀ u hu y hy r hr0)
        _ = 2 * C₀ * ENNReal.ofReal (r ^ (3 - 2 / p)) * N := by ring
    have hkey : (2 : ℝ≥0∞) * C₀ * ENNReal.ofReal (r ^ (3 - 2 / p)) * N =
        C₁ * N * ENNReal.ofReal (r ^ α) * volume W := by
      have hreal : (2 * (C₀ : ℝ)) * r ^ (3 - 2 / p) =
          ((C₁ : ℝ) * r ^ α) * ((r / 8) ^ 2 * π) := by
        have e3 : (3 : ℝ) - 2 / p = α + 2 := by rw [hα]; ring
        rw [e3, Real.rpow_add hr0, Real.rpow_two, hC₁, NNReal.coe_div, NNReal.coe_mul,
          NNReal.coe_real_pi]
        push_cast
        field_simp
        ring
      have h := congrArg ENNReal.ofReal hreal
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
        ENNReal.ofReal_ofNat, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal, ← hπ] at h
      rw [hVol]
      calc (2 : ℝ≥0∞) * C₀ * ENNReal.ofReal (r ^ (3 - 2 / p)) * N
          = (2 * C₀ * ENNReal.ofReal (r ^ (3 - 2 / p))) * N := by ring
        _ = _ := by rw [h]; ring
    rw [hkey] at hint
    have h1 := (ENNReal.mul_le_mul_iff_left hV0 hVt).1 hint
    calc ‖u x - u y‖ₑ ≤ C₁ * N * ENNReal.ofReal (r ^ α) := h1
      _ ≤ (max C₁ C₂ : ℝ≥0) * (L + N) * ENNReal.ofReal (r ^ α) := by
          gcongr
          · exact_mod_cast le_max_left _ _
          · exact le_add_self
  · -- sup bound
    rw [ofReal_norm]
    have hvol : volume (ball (0 : ℂ) 1) = NNReal.pi := by
      rw [Complex.volume_ball]; simp
    have hsub : ball (0 : ℂ) 1 ⊆ ball x 2 ∩ ball 0 1 := by
      intro w hw
      refine ⟨?_, hw⟩
      rw [mem_ball, dist_eq_norm]
      rw [mem_ball_zero_iff] at hw
      rw [mem_closedBall_zero_iff] at hx
      linarith [norm_sub_le w x]
    have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.2 (by linarith)
    have hH := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hq1
      (μ := volume.restrict (ball (0 : ℂ) 1))
      ((hu.continuousOn.mono ball_subset_closedBall).aestronglyMeasurable measurableSet_ball)
    rw [eLpNorm_one_eq_lintegral_enorm, ENNReal.toReal_one, ENNReal.toReal_ofReal (by linarith),
      div_one, Measure.restrict_apply MeasurableSet.univ, univ_inter, hvol, hπ,
      ENNReal.ofReal_rpow_of_nonneg Real.pi_pos.le (by
        rw [sub_nonneg, div_le_one (by linarith)]; linarith)] at hH
    have hint : ‖u x‖ₑ * NNReal.pi ≤ K * (L + N) := by
      rw [← hvol, ← setLIntegral_const]
      calc ∫⁻ _ in ball (0 : ℂ) 1, ‖u x‖ₑ
          ≤ ∫⁻ w in ball (0 : ℂ) 1, (‖u w‖ₑ + ‖u w - u x‖ₑ) := by
            refine lintegral_mono fun w => ?_
            have h := enorm_sub_le (a := u w) (b := u w - u x)
            rwa [sub_sub_cancel] at h
        _ = (∫⁻ w in ball (0 : ℂ) 1, ‖u w‖ₑ) + ∫⁻ w in ball (0 : ℂ) 1, ‖u w - u x‖ₑ :=
            lintegral_add_left' (μ := volume.restrict (ball (0 : ℂ) 1))
              ((hu.continuousOn.enorm.mono ball_subset_closedBall).aemeasurable (μ := volume)
                measurableSet_ball) (fun w => ‖u w - u x‖ₑ)
        _ ≤ L * ENNReal.ofReal (π ^ β) + C₀ * ENNReal.ofReal (2 ^ (3 - 2 / p)) * N := by
            refine add_le_add ?_ ?_
            · exact hH
            · exact (lintegral_mono_set hsub).trans (hC₀ u hu x hx 2 two_pos)
        _ ≤ K * (L + N) := by
            rw [mul_add]
            refine add_le_add ?_ ?_
            · rw [mul_comm]; exact mul_le_mul' le_self_add le_rfl
            · exact mul_le_mul' le_add_self le_rfl
    have h2 : ‖u x‖ₑ ≤ C₂ * (L + N) := by
      rw [hC₂c]
      have : K * (L + N) = (K / NNReal.pi * (L + N)) * NNReal.pi := by
        rw [mul_comm (K / _), mul_assoc, ENNReal.div_mul_cancel hπ0 hπt, mul_comm]
      rw [this] at hint
      exact (ENNReal.mul_le_mul_iff_left hπ0 hπt).1 hint
    refine h2.trans ?_
    gcongr
    exact_mod_cast le_max_right _ _

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem solution (p : ℝ) (hp : 2 < p) :
    ∃ C : ℝ≥0, ∀ u : ℂ → ℂ, ContDiffOn ℝ 1 u (closedBall 0 1) →
      ∀ x ∈ closedBall (0 : ℂ) 1, ∀ y ∈ closedBall (0 : ℂ) 1,
        ENNReal.ofReal ‖u x - u y‖ ≤
            C * (eLpNorm u (ENNReal.ofReal p) (volume.restrict (ball 0 1)) +
              eLpNorm (fun z => fderiv ℝ u z) (ENNReal.ofReal p) (volume.restrict (ball 0 1))) *
              ENNReal.ofReal (dist x y ^ (1 - 2 / p)) ∧
          ENNReal.ofReal ‖u x‖ ≤
            C * (eLpNorm u (ENNReal.ofReal p) (volume.restrict (ball 0 1)) +
              eLpNorm (fun z => fderiv ℝ u z) (ENNReal.ofReal p) (volume.restrict (ball 0 1))) :=
  rk1_main p hp
