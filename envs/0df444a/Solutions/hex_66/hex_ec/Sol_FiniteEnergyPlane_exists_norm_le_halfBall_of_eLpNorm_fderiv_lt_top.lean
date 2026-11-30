-- Prove2me | solution 1 for FiniteEnergyPlane.exists_norm_le_halfBall_of_eLpNorm_fderiv_lt_top
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-11-30T17:39:27.705503+00:00
-- url     : https://prove2.me/submissions/887525cb-b894-4665-bb26-d9e2e6c91eaf

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Theorems.hex_ff.hex_32.Thm_FiniteEnergyPlane_enorm_sub_le_of_convex_of_ball_subset



namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal

theorem exists_norm_le_halfBall_of_eLpNorm_fderiv_lt_top_aux {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (p : ℝ) (hp : 2 < p) (c : ℂ) (r : ℝ) (hr : 0 < r)
    (f : ℂ → F) (hf : ContDiffOn ℝ 1 f (ball c r ∩ {z : ℂ | 0 < z.im}))
    (_hfp : eLpNorm f (ENNReal.ofReal p) (volume.restrict (ball c r ∩ {z : ℂ | 0 < z.im})) < ⊤)
    (hdf : eLpNorm (fderiv ℝ f) (ENNReal.ofReal p)
      (volume.restrict (ball c r ∩ {z : ℂ | 0 < z.im})) < ⊤) :
    ∃ M : ℝ, ∀ z ∈ ball c r ∩ {z : ℂ | 0 < z.im}, ‖f z‖ ≤ M := by
  set V : Set ℂ := ball c r ∩ {z : ℂ | 0 < z.im} with hV
  rcases Set.eq_empty_or_nonempty V with hVe | ⟨z₀, hz₀⟩
  · exact ⟨0, fun z hz => by rw [hVe] at hz; exact hz.elim⟩
  have hVo : IsOpen V := isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_im)
  obtain ⟨ε, hε, hεV⟩ := Metric.isOpen_iff.1 hVo z₀ hz₀
  have hVc : Convex ℝ V := by
    refine (convex_ball c r).inter ?_
    intro x hx y hy a b ha hb hab
    simp only [mem_setOf_eq] at hx hy ⊢
    simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]
    rcases ha.lt_or_eq with ha' | ha'
    · nlinarith [mul_pos ha' hx, mul_nonneg hb hy.le]
    · subst ha'; simp at hab; subst hab; simpa using hy
  set ρ : ℝ := min ε r with hρ
  have hρ0 : 0 < ρ := lt_min hε hr
  have hρR : ρ ≤ 2 * r := (min_le_right _ _).trans (by linarith)
  obtain ⟨K, hK⟩ := enorm_sub_le_of_convex_of_ball_subset (E := F) p hp ρ (2 * r) hρ0 hρR
  have hB : ball z₀ ρ ⊆ V := (ball_subset_ball (min_le_left _ _)).trans hεV
  have hUR : V ⊆ ball z₀ (2 * r) := by
    intro z hz
    have h1 := hz.1; have h2 := hz₀.1
    rw [mem_ball] at h1 h2 ⊢
    calc dist z z₀ ≤ dist z c + dist c z₀ := dist_triangle _ _ _
      _ < r + r := by rw [dist_comm c z₀]; linarith
      _ = 2 * r := by ring
  set B := ENNReal.ofReal K * eLpNorm (fderiv ℝ f) (ENNReal.ofReal p) (volume.restrict V)
    with hBdef
  have hBt : B ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hdf.ne
  refine ⟨‖f z₀‖ + B.toReal, fun z hz => ?_⟩
  have h := hK V z₀ hVc hB hUR f hf z hz
  have h' : ‖f z - f z₀‖ ≤ B.toReal := by
    rw [← ofReal_norm_eq_enorm] at h
    exact (ENNReal.ofReal_le_iff_le_toReal hBt).1 h
  calc ‖f z‖ = ‖(f z - f z₀) + f z₀‖ := by rw [sub_add_cancel]
    _ ≤ ‖f z - f z₀‖ + ‖f z₀‖ := norm_add_le _ _
    _ ≤ B.toReal + ‖f z₀‖ := by linarith
    _ = ‖f z₀‖ + B.toReal := by ring

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric

theorem solution {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (p : ℝ) (hp : 2 < p) (c : ℂ) (r : ℝ) (hr : 0 < r)
    (f : ℂ → F) (hf : ContDiffOn ℝ 1 f (ball c r ∩ {z : ℂ | 0 < z.im}))
    (hfp : eLpNorm f (ENNReal.ofReal p) (volume.restrict (ball c r ∩ {z : ℂ | 0 < z.im})) < ⊤)
    (hdf : eLpNorm (fderiv ℝ f) (ENNReal.ofReal p)
      (volume.restrict (ball c r ∩ {z : ℂ | 0 < z.im})) < ⊤) :
    ∃ M : ℝ, ∀ z ∈ ball c r ∩ {z : ℂ | 0 < z.im}, ‖f z‖ ≤ M :=
  FiniteEnergyPlane.exists_norm_le_halfBall_of_eLpNorm_fderiv_lt_top_aux p hp c r hr f hf hfp hdf
