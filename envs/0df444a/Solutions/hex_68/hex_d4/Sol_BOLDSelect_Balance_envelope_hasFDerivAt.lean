-- Prove2me | solution 1 for BOLDSelect.Balance.envelope_hasFDerivAt
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T13:17:47.507663+00:00
-- url     : https://prove2.me/submissions/9c2b020a-f60a-4818-9694-8a3615917f02

import Mathlib

open Filter Topology Asymptotics

namespace BOLDSelect.Balance

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution (Γ : ℝ × ℝ → ℝ) (f g : ℝ → ℝ) (U : ℝ × ℝ → ℝ) (z₀ : ℝ × ℝ)
    (hle : ∀ᶠ z in 𝓝 z₀, ∀ u, Γ z ≤ z.1 * f u + z.2 * g u)
    (hle₀ : ∀ u, Γ z₀ ≤ z₀.1 * f u + z₀.2 * g u)
    (heq : ∀ᶠ z in 𝓝 z₀, Γ z = z.1 * f (U z) + z.2 * g (U z))
    (heq₀ : Γ z₀ = z₀.1 * f (U z₀) + z₀.2 * g (U z₀))
    (hf : Tendsto (fun z => f (U z)) (𝓝 z₀) (𝓝 (f (U z₀))))
    (hg : Tendsto (fun z => g (U z)) (𝓝 z₀) (𝓝 (g (U z₀)))) :
    HasFDerivAt Γ (f (U z₀) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      g (U z₀) • ContinuousLinearMap.snd ℝ ℝ ℝ) z₀ := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  set a := f (U z₀)
  set b := g (U z₀)
  rw [isLittleO_iff]
  intro c hc
  have hf' : ∀ᶠ h : ℝ × ℝ in 𝓝 0, |f (U (z₀ + h)) - a| < c / 2 := by
    have h2 : Tendsto (fun h : ℝ × ℝ => f (U (z₀ + h))) (𝓝 0) (𝓝 a) := by
      have hc0 : Tendsto (fun h : ℝ × ℝ => z₀ + h) (𝓝 0) (𝓝 z₀) := by
        simpa using (tendsto_id (x := 𝓝 (0 : ℝ × ℝ))).const_add z₀
      exact hf.comp hc0
    exact (Metric.tendsto_nhds.mp h2 (c / 2) (by linarith)).mono fun h hh => by
      simpa [Real.dist_eq] using hh
  have hg' : ∀ᶠ h : ℝ × ℝ in 𝓝 0, |g (U (z₀ + h)) - b| < c / 2 := by
    have hc0 : Tendsto (fun h : ℝ × ℝ => z₀ + h) (𝓝 0) (𝓝 z₀) := by
      simpa using (tendsto_id (x := 𝓝 (0 : ℝ × ℝ))).const_add z₀
    exact (Metric.tendsto_nhds.mp (hg.comp hc0) (c / 2) (by linarith)).mono fun h hh => by
      simpa [Real.dist_eq] using hh
  have hc0 : Tendsto (fun h : ℝ × ℝ => z₀ + h) (𝓝 0) (𝓝 z₀) := by
    simpa using (tendsto_id (x := 𝓝 (0 : ℝ × ℝ))).const_add z₀
  filter_upwards [hf', hg', hc0.eventually hle, hc0.eventually heq] with h h1 h2 h3 h4
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, Real.norm_eq_abs]
  have hn1 : |h.1| ≤ ‖h‖ := norm_fst_le h
  have hn2 : |h.2| ≤ ‖h‖ := norm_snd_le h
  -- upper bound with u = U z₀
  have up := h3 (U z₀)
  -- lower bound using optimality at z₀
  have lo := hle₀ (U (z₀ + h))
  simp only [Prod.fst_add, Prod.snd_add] at up h4
  set F := f (U (z₀ + h))
  set G := g (U (z₀ + h))
  -- error e = Γ(z₀+h) - Γ z₀ - (a h.1 + b h.2)
  have e_le : Γ (z₀ + h) - Γ z₀ - (a * h.1 + b * h.2) ≤ 0 := by
    rw [heq₀]; nlinarith
  have e_ge : h.1 * (F - a) + h.2 * (G - b) ≤ Γ (z₀ + h) - Γ z₀ - (a * h.1 + b * h.2) := by
    rw [h4]; nlinarith
  have b1 : |h.1 * (F - a)| ≤ ‖h‖ * (c / 2) := by
    rw [abs_mul]; exact mul_le_mul hn1 h1.le (abs_nonneg _) (norm_nonneg _)
  have b2 : |h.2 * (G - b)| ≤ ‖h‖ * (c / 2) := by
    rw [abs_mul]; exact mul_le_mul hn2 h2.le (abs_nonneg _) (norm_nonneg _)
  rw [abs_le] at b1 b2
  rw [abs_le]
  constructor <;> nlinarith [norm_nonneg h]


