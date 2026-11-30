-- Prove2me | solution 1 for LevyStochCalc.Ito.JumpFormula.continuous_uncurry_mollifyTime
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T14:00:49.628649+00:00
-- url     : https://prove2.me/submissions/e64a4c9c-7507-4535-ad47-403e0f76cbd3

import Definitions.hex_0f.hex_11.Def_LevyStochCalc_Ito_C12Mollify_F000
open MeasureTheory Filter Topology
open scoped Convolution
namespace LevyStochCalc.Ito.JumpFormula
variable {n : ℕ} {u : ℝ → (Fin n → ℝ) → ℝ}
theorem _root_.solution (hu : Continuous (Function.uncurry u))
    (ρ : ContDiffBump (0 : ℝ)) : Continuous (Function.uncurry (mollifyTime u ρ)) := by
  have hfun : Function.uncurry (mollifyTime u ρ)
      = fun p : ℝ × (Fin n → ℝ) => ∫ r : ℝ, ρ.normed volume r * u (p.1 - r) p.2 := rfl
  rw [hfun, continuous_iff_continuousAt]
  rintro ⟨t₀, x₀⟩
  have hρc : Continuous (ρ.normed volume) := (ρ.contDiff_normed (n := 0)).continuous
  have hsec : ∀ p : ℝ × (Fin n → ℝ),
      Continuous fun r : ℝ => ρ.normed volume r * u (p.1 - r) p.2 := fun p =>
    hρc.mul (hu.comp ((continuous_const.sub continuous_id).prodMk continuous_const))
  set K : Set (ℝ × (Fin n → ℝ)) :=
    Set.Icc (t₀ - 1 - ρ.rOut) (t₀ + 1 + ρ.rOut) ×ˢ Metric.closedBall x₀ 1 with hKdef
  have hKc : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn hu.continuousOn
  have hmem : (t₀, x₀) ∈ Set.Ioo (t₀ - 1) (t₀ + 1) ×ˢ Metric.ball x₀ 1 :=
    ⟨Set.mem_Ioo.mpr ⟨by linarith, by linarith⟩, Metric.mem_ball_self one_pos⟩
  have hbound : ∀ᶠ p : ℝ × (Fin n → ℝ) in 𝓝 (t₀, x₀),
      ∀ᵐ r : ℝ, ‖ρ.normed volume r * u (p.1 - r) p.2‖ ≤ ρ.normed volume r * M := by
    filter_upwards [(isOpen_Ioo.prod Metric.isOpen_ball).eventually_mem hmem] with p hp
    refine Eventually.of_forall fun r => ?_
    rcases eq_or_lt_of_le (ρ.nonneg_normed r) with hr | hr
    · rw [← hr]
      simp
    · have hrb : |r| < ρ.rOut := by
        have hmem' : r ∈ Metric.ball (0 : ℝ) ρ.rOut := by
          rw [← ρ.support_normed_eq (μ := volume)]
          exact hr.ne'
        simpa [Real.dist_eq] using hmem'
      have hpx : (p.1 - r, p.2) ∈ K := by
        obtain ⟨hp1, hp2⟩ := hp
        obtain ⟨hl, hu'⟩ := Set.mem_Ioo.mp hp1
        obtain ⟨hr1, hr2⟩ := abs_lt.mp hrb
        exact ⟨Set.mem_Icc.mpr ⟨by linarith, by linarith⟩,
          Metric.ball_subset_closedBall hp2⟩
      have hle : |u (p.1 - r) p.2| ≤ M := by simpa using hM _ hpx
      have hnorm : ‖ρ.normed volume r * u (p.1 - r) p.2‖
          = ρ.normed volume r * |u (p.1 - r) p.2| := by
        simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg (ρ.nonneg_normed r)]
      rw [hnorm]
      exact mul_le_mul_of_nonneg_left hle (ρ.nonneg_normed r)
  refine continuousAt_of_dominated (Eventually.of_forall fun p => (hsec p).aestronglyMeasurable)
    hbound (ρ.integrable_normed.mul_const M) (Eventually.of_forall fun r => ?_)
  exact (continuous_const.mul
    (hu.comp ((continuous_fst.sub continuous_const).prodMk continuous_snd))).continuousAt
end LevyStochCalc.Ito.JumpFormula
