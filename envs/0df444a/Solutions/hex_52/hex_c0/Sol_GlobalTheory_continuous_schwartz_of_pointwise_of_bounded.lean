-- Prove2me | solution 1 for GlobalTheory.continuous_schwartz_of_pointwise_of_bounded
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:40:14.969426+00:00
-- url     : https://prove2.me/submissions/e5c29f54-5b26-4f71-b236-9bb4044fa47a

import Mathlib
import Definitions.hex_6e.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzContinuousOfSeminormBounds
import Theorems.hex_39.hex_02.Thm_GlobalTheory_schwartz_weighted_bound_of_cover

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Metric Filter Topology
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {D S : Type} [NormedAddCommGroup D]
    [NormedSpace ℝ D] [FiniteDimensional ℝ D] [TopologicalSpace S]
    (f : S → SchwartzMap D ℂ)
    (hpt : ∀ (n : ℕ) (x : D), Continuous fun s => iteratedFDeriv ℝ n (f s) x)
    (hbd : ∀ m n : ℕ, ∃ c : S → ℝ, Continuous c ∧ ∀ s, SchwartzMap.seminorm ℂ m n (f s) ≤ c s) :
    Continuous f := by
  rw [continuous_iff_continuousAt]
  intro s₀
  unfold ContinuousAt
  rw [(schwartz_withSeminorms ℂ D ℂ).tendsto_nhds]
  rintro ⟨m, n⟩ ε hε
  rw [SchwartzMap.schwartzSeminormFamily_apply]
  obtain ⟨c1, hc1, hb1⟩ := hbd (m + 1) n
  obtain ⟨c2, hc2, hb2⟩ := hbd 0 (n + 1)
  have hc10 : 0 ≤ c1 s₀ := le_trans (apply_nonneg _ _) (hb1 s₀)
  have hc20 : 0 ≤ c2 s₀ := le_trans (apply_nonneg _ _) (hb2 s₀)
  set K : ℝ := (2 * c1 s₀ + 1) + (2 * c2 s₀ + 1) with hKdef
  have hK : 0 ≤ K := by positivity
  set R : ℝ := (2 * K + 1) / ε with hRdef
  have hR : 0 < R := by positivity
  set δ : ℝ := ε / (4 * (R ^ m * K + 1)) with hδdef
  have hδ : 0 < δ := by positivity
  set η : ℝ := ε / (4 * (R ^ m + 1)) with hηdef
  have hη : 0 < η := by positivity
  obtain ⟨t, -, htf, hcov⟩ := (isCompact_closedBall (0 : D) R).finite_cover_balls hδ
  have ev1 : ∀ᶠ s in 𝓝 s₀, c1 s < c1 s₀ + 1 :=
    (hc1.tendsto s₀).eventually_lt_const (lt_add_one _)
  have ev2 : ∀ᶠ s in 𝓝 s₀, c2 s < c2 s₀ + 1 :=
    (hc2.tendsto s₀).eventually_lt_const (lt_add_one _)
  have ev3 : ∀ᶠ s in 𝓝 s₀, ∀ y ∈ t,
      ‖iteratedFDeriv ℝ n (f s) y - iteratedFDeriv ℝ n (f s₀) y‖ < η := by
    refine (Filter.eventually_all_finite htf).2 fun y _ => ?_
    have := Metric.tendsto_nhds.1 ((hpt n y).tendsto s₀) η hη
    simpa [dist_eq_norm] using this
  filter_upwards [ev1, ev2, ev3] with s h1 h2 h3
  have hD : ∀ k (x : D), iteratedFDeriv ℝ k (⇑(f s - f s₀)) x
      = iteratedFDeriv ℝ k (f s) x - iteratedFDeriv ℝ k (f s₀) x := by
    intro k x
    have hc : (⇑(f s - f s₀)) = ⇑(f s) - ⇑(f s₀) := by ext z; simp
    rw [hc]
    exact iteratedFDeriv_sub_apply (((f s).smooth k).contDiffAt) (((f s₀).smooth k).contDiffAt)
  have hs1 : SchwartzMap.seminorm ℂ (m + 1) n (f s - f s₀) ≤ K := by
    have := map_sub_le_add (SchwartzMap.seminorm ℂ (m + 1) n) (f s) (f s₀)
    have := hb1 s; have := hb1 s₀; have := hb2 s; have := hb2 s₀
    have : 0 ≤ c2 s₀ := hc20
    linarith
  have hs2 : SchwartzMap.seminorm ℂ 0 (n + 1) (f s - f s₀) ≤ K := by
    have := map_sub_le_add (SchwartzMap.seminorm ℂ 0 (n + 1)) (f s) (f s₀)
    have := hb1 s; have := hb1 s₀; have := hb2 s; have := hb2 s₀
    linarith
  have hpts : ∀ y ∈ t, ‖iteratedFDeriv ℝ n (⇑(f s - f s₀)) y‖ ≤ η := by
    intro y hy; rw [hD]; exact (h3 y hy).le
  have hbound := schwartz_weighted_bound_of_cover (f s - f s₀) m n hR t hcov hpts hs1 hs2
  have hle := SchwartzMap.seminorm_le_bound ℂ m n (f s - f s₀)
    (le_max_of_le_left (div_nonneg hK hR.le)) hbound
  refine lt_of_le_of_lt hle (max_lt ?_ ?_)
  · rw [div_lt_iff₀ hR, hRdef]
    field_simp
    nlinarith
  · have hRm : 0 ≤ R ^ m := pow_nonneg hR.le _
    have e1 : R ^ m * η ≤ ε / 4 := by
      rw [hηdef, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have e2 : R ^ m * (K * δ) ≤ ε / 4 := by
      rw [hδdef, ← mul_assoc, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      have : 0 ≤ R ^ m * K := mul_nonneg hRm hK
      nlinarith
    nlinarith
end GlobalTheory
