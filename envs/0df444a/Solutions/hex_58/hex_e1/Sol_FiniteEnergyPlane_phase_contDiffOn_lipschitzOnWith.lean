-- Prove2me | solution 1 for FiniteEnergyPlane.phase_contDiffOn_lipschitzOnWith
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-11-27T17:36:07.975466+00:00
-- url     : https://prove2.me/submissions/b37d953a-2a78-4c42-87ee-11defdc5273d

import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.EMetricSpace.Lipschitz
import Theorems.hex_81.hex_98.Thm_FiniteEnergyPlane_contDiffOn_comp_arg
import Theorems.hex_b5.hex_a8.Thm_FiniteEnergyPlane_exists_lipschitz_near_compact
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.LinearAlgebra.Complex.FiniteDimensional



namespace FiniteEnergyPlane

open Metric Complex
open scoped Real NNReal ContDiff

/-- For `x, y` outside the open unit ball, `‖x/‖x‖ - y/‖y‖‖ ≤ 2 ‖x - y‖`. -/
lemma norm_normalize_sub_le_RH16 {x y : ℂ} (hx : 1 ≤ ‖x‖) (hy : 1 ≤ ‖y‖) :
    ‖((‖x‖⁻¹ : ℝ) : ℂ) * x - ((‖y‖⁻¹ : ℝ) : ℂ) * y‖ ≤ 2 * ‖x - y‖ := by
  have hx0 : 0 < ‖x‖ := by linarith
  have hy0 : 0 < ‖y‖ := by linarith
  have h : ((‖x‖⁻¹ : ℝ) : ℂ) * x - ((‖y‖⁻¹ : ℝ) : ℂ) * y =
      ((‖x‖⁻¹ : ℝ) : ℂ) * (x - y) + ((‖x‖⁻¹ - ‖y‖⁻¹ : ℝ) : ℂ) * y := by
    push_cast; ring
  rw [h]
  have h1 : ‖((‖x‖⁻¹ : ℝ) : ℂ) * (x - y)‖ ≤ ‖x - y‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hx0)]
    calc ‖x‖⁻¹ * ‖x - y‖ ≤ 1 * ‖x - y‖ := by
          gcongr; exact inv_le_one_of_one_le₀ hx
      _ = ‖x - y‖ := one_mul _
  have h2 : ‖((‖x‖⁻¹ - ‖y‖⁻¹ : ℝ) : ℂ) * y‖ ≤ ‖x - y‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have : (‖x‖⁻¹ - ‖y‖⁻¹) * ‖y‖ = (‖y‖ - ‖x‖) / ‖x‖ := by field_simp
    rw [← abs_norm y, ← abs_mul, abs_norm y, this, abs_div, abs_norm]
    calc |‖y‖ - ‖x‖| / ‖x‖ ≤ |‖y‖ - ‖x‖| / 1 := by
          gcongr
      _ = |‖y‖ - ‖x‖| := div_one _
      _ ≤ ‖y - x‖ := abs_norm_sub_norm_le y x
      _ = ‖x - y‖ := norm_sub_rev y x
  linarith [norm_add_le (((‖x‖⁻¹ : ℝ) : ℂ) * (x - y)) (((‖x‖⁻¹ - ‖y‖⁻¹ : ℝ) : ℂ) * y)]

/-- Let `φ : ℝ → ℂ` be `C¹`, `1`-periodic and nowhere zero. The map
`a z = φ(arg z / 2π) / conj (φ(arg z / 2π))` is `C¹` on `ℂ \ {0}`, has modulus one everywhere,
and is Lipschitz outside the open unit disk. -/
theorem phase_contDiffOn_lipschitzOnWith_aux (φ : ℝ → ℂ) (hφ : ContDiff ℝ 1 φ)
    (hper : Function.Periodic φ 1) (h0 : ∀ t, φ t ≠ 0) :
    ContDiffOn ℝ 1 (fun z : ℂ => φ (arg z / (2 * π)) / starRingEnd ℂ (φ (arg z / (2 * π))))
        {0}ᶜ ∧
      (∀ z : ℂ, ‖φ (arg z / (2 * π)) / starRingEnd ℂ (φ (arg z / (2 * π)))‖ = 1) ∧
      ∃ L : ℝ≥0, LipschitzOnWith L
        (fun z : ℂ => φ (arg z / (2 * π)) / starRingEnd ℂ (φ (arg z / (2 * π)))) (ball 0 1)ᶜ := by
  set a : ℂ → ℂ := fun z => φ (arg z / (2 * π)) / starRingEnd ℂ (φ (arg z / (2 * π))) with ha
  have hΦ : ContDiffOn ℝ 1 (fun z : ℂ => φ (arg z / (2 * π))) {0}ᶜ := contDiffOn_comp_arg hφ hper
  have hconjΦ : ContDiffOn ℝ 1 (fun z : ℂ => starRingEnd ℂ (φ (arg z / (2 * π)))) {0}ᶜ :=
    conjCLE.toContinuousLinearMap.contDiff.comp_contDiffOn hΦ
  have hsmooth : ContDiffOn ℝ 1 a {0}ᶜ := by
    have := hΦ.mul (hconjΦ.inv fun z _ => by simpa using h0 (arg z / (2 * π)))
    exact this.congr fun z _ => div_eq_mul_inv _ _
  have hnorm : ∀ z, ‖a z‖ = 1 := by
    intro z
    simp only [a, norm_div, Complex.norm_conj]
    exact div_self (norm_ne_zero_iff.2 (h0 _))
  refine ⟨hsmooth, hnorm, ?_⟩
  -- Lipschitz on the unit circle
  obtain ⟨δ, hδ, D, hD0, hD⟩ := exists_lipschitz_near_compact (f := a) isOpen_compl_singleton
    hsmooth (isCompact_sphere (0 : ℂ) 1) (by
      intro z hz; simp only [mem_sphere, dist_zero_right] at hz
      intro h; simp [Set.mem_singleton_iff.1 h] at hz)
  set L₁ : ℝ := max D (2 / δ)
  have hS : ∀ x ∈ sphere (0 : ℂ) 1, ∀ y ∈ sphere (0 : ℂ) 1, ‖a x - a y‖ ≤ L₁ * ‖x - y‖ := by
    intro x hx y hy
    by_cases hxy : ‖x - y‖ ≤ δ
    · have hy' : y ∈ closedBall x δ := by rw [mem_closedBall, dist_comm, dist_eq_norm]; exact hxy
      calc ‖a x - a y‖ ≤ D * ‖x - y‖ := ((hD x hx).2 x (mem_closedBall_self hδ.le)).2 y hy'
        _ ≤ L₁ * ‖x - y‖ := by gcongr; exact le_max_left _ _
    · push_neg at hxy
      calc ‖a x - a y‖ ≤ ‖a x‖ + ‖a y‖ := norm_sub_le _ _
        _ = 2 / δ * δ := by rw [hnorm, hnorm]; field_simp; norm_num
        _ ≤ L₁ * ‖x - y‖ :=
          mul_le_mul (le_max_right _ _) hxy.le hδ.le ((div_pos two_pos hδ).le.trans (le_max_right _ _))
  -- radial invariance
  have hrad : ∀ x : ℂ, x ≠ 0 → a x = a (((‖x‖⁻¹ : ℝ) : ℂ) * x) := by
    intro x hx
    simp only [a, arg_real_mul x (inv_pos.2 (norm_pos_iff.2 hx))]
  have hnormalize : ∀ x : ℂ, x ≠ 0 → ((‖x‖⁻¹ : ℝ) : ℂ) * x ∈ sphere (0 : ℂ) 1 := by
    intro x hx
    rw [mem_sphere, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 (norm_pos_iff.2 hx)), inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]
  refine ⟨(2 * L₁).toNNReal, LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩
  simp only [Set.mem_compl_iff, mem_ball, dist_zero_right, not_lt] at hx hy
  have hx0 : x ≠ 0 := by intro h; rw [h, norm_zero] at hx; linarith
  have hy0 : y ≠ 0 := by intro h; rw [h, norm_zero] at hy; linarith
  rw [dist_eq_norm, dist_eq_norm, hrad x hx0, hrad y hy0]
  have hL₁ : 0 ≤ L₁ := hD0.trans (le_max_left _ _)
  calc ‖a (((‖x‖⁻¹ : ℝ) : ℂ) * x) - a (((‖y‖⁻¹ : ℝ) : ℂ) * y)‖
      ≤ L₁ * ‖((‖x‖⁻¹ : ℝ) : ℂ) * x - ((‖y‖⁻¹ : ℝ) : ℂ) * y‖ :=
        hS _ (hnormalize x hx0) _ (hnormalize y hy0)
    _ ≤ L₁ * (2 * ‖x - y‖) := by gcongr; exact norm_normalize_sub_le_RH16 hx hy
    _ = ((2 * L₁).toNNReal : ℝ) * ‖x - y‖ := by
        rw [Real.coe_toNNReal _ (by positivity)]; ring

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric Complex
open scoped Real NNReal ContDiff

theorem solution (φ : ℝ → ℂ) (hφ : ContDiff ℝ 1 φ)
    (hper : Function.Periodic φ 1) (h0 : ∀ t, φ t ≠ 0) :
    ContDiffOn ℝ 1 (fun z : ℂ => φ (arg z / (2 * π)) / starRingEnd ℂ (φ (arg z / (2 * π))))
        {0}ᶜ ∧
      (∀ z : ℂ, ‖φ (arg z / (2 * π)) / starRingEnd ℂ (φ (arg z / (2 * π)))‖ = 1) ∧
      ∃ L : ℝ≥0, LipschitzOnWith L
        (fun z : ℂ => φ (arg z / (2 * π)) / starRingEnd ℂ (φ (arg z / (2 * π)))) (ball 0 1)ᶜ :=
  phase_contDiffOn_lipschitzOnWith_aux φ hφ hper h0
