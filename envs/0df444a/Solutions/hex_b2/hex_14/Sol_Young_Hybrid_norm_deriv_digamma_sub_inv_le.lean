-- Prove2me | solution 1 for Young.Hybrid.norm_deriv_digamma_sub_inv_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:54:51.764053+00:00
-- url     : https://prove2.me/submissions/996a14ed-bf69-42c7-9206-4b134957caa5

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_eb.hex_58.Def_Young_Hybrid_GammaFactor
import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Theorems.hex_ab.hex_c1.Thm_Young_Hybrid_differentiableOn_digamma_rhp
import Theorems.hex_03.hex_da.Thm_Young_Hybrid_isOpen_rhp
import Theorems.hex_36.hex_f2.Thm_Young_Hybrid_ne_zero_of_re_pos
import Theorems.hex_4a.hex_bd.Thm_Young_Hybrid_norm_digamma_sub_log_le
import Mathlib

/-!
# The gamma factor `γ_s(r)` of Young's (4.4) (Theorem 1.5, stage A1)

* `norm_deriv_digamma_sub_inv_le`: `|ψ'(z) - 1/z| ≤ C_δ/|z|²` for `Re z ≥ δ`, by the Cauchy
  estimate applied to `ψ(z) - log z + 1/(2z)`.
-/

open Filter Topology MeasureTheory Set Metric

namespace Young.Hybrid



theorem slitPlane_of_re_pos {z : ℂ} (hz : 0 < z.re) : z ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inl hz)



theorem differentiableOn_digammaErr : DifferentiableOn ℂ digammaErr rhp := by
  intro z hz
  have hz' : 0 < z.re := hz
  refine DifferentiableAt.differentiableWithinAt ?_
  unfold digammaErr
  refine ((differentiableOn_digamma_rhp.differentiableAt (isOpen_rhp.mem_nhds hz)).sub
    (Complex.differentiableAt_log (slitPlane_of_re_pos hz'))).add ?_
  exact (differentiableAt_const _).div (differentiableAt_id.const_mul _)
    (mul_ne_zero two_ne_zero (ne_zero_of_re_pos hz'))

theorem hasDerivAt_digammaErr {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt digammaErr (deriv Complex.digamma z - z⁻¹ - 1 / (2 * z ^ 2)) z := by
  have hz0 := ne_zero_of_re_pos hz
  have h1 := (differentiableOn_digamma_rhp.differentiableAt (isOpen_rhp.mem_nhds hz)).hasDerivAt
  have h2 := Complex.hasDerivAt_log (slitPlane_of_re_pos hz)
  have h3 : HasDerivAt (fun w : ℂ ↦ 1 / (2 * w)) (-(1 / (2 * z ^ 2))) z := by
    have := ((hasDerivAt_id z).const_mul 2).inv (mul_ne_zero two_ne_zero hz0)
    convert this using 1
    all_goals try (with_reducible_and_instances rfl)
    · ext w; simp [one_div]
    · simp; field_simp
  have := (h1.sub h2).add h3
  have e : digammaErr = Complex.digamma - Complex.log + fun w ↦ 1 / (2 * w) := by
    ext w; simp [digammaErr]
  rw [e]
  convert this using 1
  all_goals try (with_reducible_and_instances rfl)




/-! ### The gamma factor and its size -/















end Young.Hybrid



open Filter Topology MeasureTheory Set Metric
open Young
open Young.Hybrid

/-- `|ψ'(z) - 1/z| ≤ C_δ/|z|²` for `Re z ≥ δ > 0`. -/
theorem solution {δ : ℝ} (hδ : 0 < δ) {z : ℂ} (hz : δ ≤ z.re) :
    ‖deriv Complex.digamma z - 1 / z‖ ≤ (1 / 2 + 2 * (8 / δ + 4) / (3 * δ)) / ‖z‖ ^ 2 := by
  have hz' : 0 < z.re := hδ.trans_le hz
  have hz0 := ne_zero_of_re_pos hz'
  set R := ‖z‖ with hR
  have hRpos : 0 < R := norm_pos_iff.mpr hz0
  have hRδ : δ ≤ R := hz.trans (Complex.re_le_norm z)
  set ρ := z.re / 2 with hρ
  have hρpos : 0 < ρ := by positivity
  have hρR : ρ ≤ R / 2 := by
    have := Complex.re_le_norm z; rw [hρ]; linarith
  -- the Cauchy estimate on the circle of radius `ρ`
  have hball : closedBall z ρ ⊆ rhp := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm] at hw
    show 0 < w.re
    have := Complex.abs_re_le_norm (w - z)
    rw [Complex.sub_re] at this
    have := (abs_le.mp (this.trans hw)).1
    linarith
  set Cz := (8 / R ^ 3 + 4 / R ^ 2) / 3 with hCz
  have hsph : ∀ w ∈ sphere z ρ, ‖digammaErr w‖ ≤ Cz := by
    intro w hw
    have hw' : 0 < w.re := hball (sphere_subset_closedBall hw)
    rw [mem_sphere, dist_eq_norm] at hw
    have hwR : R / 2 ≤ ‖w‖ := by
      have := norm_sub_norm_le z (z - w)
      rw [sub_sub_cancel, norm_sub_rev, hw] at this
      linarith
    have hwpos : 0 < ‖w‖ := by linarith
    refine (norm_digamma_sub_log_le hw').trans ?_
    rw [hCz]
    have h3 : 1 / ‖w‖ ^ 3 ≤ 8 / R ^ 3 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [pow_le_pow_left₀ (by positivity) hwR 3]
    have h2 : 1 / ‖w‖ ^ 2 ≤ 4 / R ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [pow_le_pow_left₀ (by positivity) hwR 2]
    linarith
  have hC := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρpos
    (differentiableOn_digammaErr.diffContOnCl_ball hball) hsph
  rw [(hasDerivAt_digammaErr hz').deriv] at hC
  have hsplit : deriv Complex.digamma z - 1 / z =
      (deriv Complex.digamma z - z⁻¹ - 1 / (2 * z ^ 2)) + 1 / (2 * z ^ 2) := by
    rw [one_div z]; ring
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  have hlast : ‖1 / (2 * z ^ 2)‖ = 1 / 2 / R ^ 2 := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_two, norm_pow]; ring
  rw [hlast]
  have hCz' : Cz / ρ ≤ 2 * (8 / δ + 4) / (3 * δ) / R ^ 2 := by
    have h8 : 8 / R ^ 3 ≤ 8 / δ / R ^ 2 := by
      rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [pow_pos hRpos 2]
    have hCz2 : Cz ≤ (8 / δ + 4) / 3 / R ^ 2 := by
      rw [hCz]
      have : (8 / δ + 4) / 3 / R ^ 2 = (8 / δ / R ^ 2 + 4 / R ^ 2) / 3 := by ring
      rw [this]
      linarith
    have hρδ : δ / 2 ≤ ρ := by rw [hρ]; linarith
    calc Cz / ρ ≤ (8 / δ + 4) / 3 / R ^ 2 / (δ / 2) :=
          div_le_div₀ (by positivity) hCz2 (by positivity) hρδ
      _ = 2 * (8 / δ + 4) / (3 * δ) / R ^ 2 := by field_simp
  have : (1 / 2 + 2 * (8 / δ + 4) / (3 * δ)) / R ^ 2 =
      2 * (8 / δ + 4) / (3 * δ) / R ^ 2 + 1 / 2 / R ^ 2 := by ring
  rw [this]
  linarith
