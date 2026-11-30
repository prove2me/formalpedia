-- Prove2me | solution 1 for PolyakJuditsky.Averaging.iterate_tendsto_ae
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T14:16:16.838383+00:00
-- url     : https://prove2.me/submissions/7962a232-7f4a-4a05-9030-59f34d02eb51

import Theorems.hex_21.hex_92.Thm_PolyakJuditsky_Averaging_lyapunov_drift_summable
import Theorems.hex_a7.hex_41.Thm_PolyakJuditsky_Averaging_lyapunov_value_converges
import Theorems.hex_d5.hex_97.Thm_PolyakJuditsky_Averaging_step_size_mul_t_tendsto_top
open MeasureTheory ProbabilityTheory Filter Topology
namespace PJ_F1M
open PolyakJuditsky.Averaging
theorem not_summable_step (γ : ℕ → ℝ)
    (hγt : Tendsto (fun t : ℕ => (t : ℝ) * γ t) atTop atTop) :
    ¬ Summable (fun t : ℕ => γ (t + 1)) := by
  intro hs
  have hs' : Summable γ := (summable_nat_add_iff 1).1 hs
  apply Real.not_summable_natCast_inv
  refine Summable.of_norm_bounded_eventually hs' ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [hγt.eventually_ge_atTop 1, eventually_ge_atTop 1] with n hn hn1
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  rw [Real.norm_of_nonneg (inv_nonneg.2 hnpos.le), inv_le_iff_one_le_mul₀' hnpos]
  linarith
theorem pathwise {N : ℕ} (x : ℕ → EuclideanSpace ℝ (Fin N)) (xstar : EuclideanSpace ℝ (Fin N))
    (γ : ℕ → ℝ) (R : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (hR : Continuous R)
    (V : EuclideanSpace ℝ (Fin N) → ℝ) (hVc : Continuous V) (hgc : Continuous (gradient V))
    (α : ℝ) (hα : 0 < α) (hVlow : ∀ y, α * ‖y‖ ^ 2 ≤ V y) (hV0 : V 0 = 0)
    (hpos : ∀ x, x ≠ xstar → 0 < inner ℝ (gradient V (x - xstar)) (R x))
    (hγpos : ∀ t, 0 < γ (t + 1)) (hnot : ¬ Summable (fun t : ℕ => γ (t + 1)))
    (c : ℝ) (hc : Tendsto (fun t => V (x t - xstar)) atTop (𝓝 c))
    (hs : Summable (fun t : ℕ => γ (t + 1) * inner ℝ (gradient V (x t - xstar)) (R (x t)))) :
    Tendsto x atTop (𝓝 xstar) := by
  have hVnn : ∀ y, 0 ≤ V y := fun y => le_trans (by positivity) (hVlow y)
  have hc0 : 0 ≤ c := ge_of_tendsto hc (Eventually.of_forall fun t => hVnn _)
  rcases hc0.lt_or_eq with hcpos | hc0
  · exfalso
    obtain ⟨r, hr, hrV⟩ : ∃ r > 0, ∀ y : EuclideanSpace ℝ (Fin N), ‖y‖ < r → V y < c / 2 := by
      have := Metric.continuousAt_iff.1 (hVc.continuousAt (x := 0)) (c / 2) (by linarith)
      obtain ⟨r, hr, h⟩ := this
      refine ⟨r, hr, fun y hy => ?_⟩
      have h1 := h (x := y) (by simpa [dist_eq_norm] using hy)
      rw [hV0, Real.dist_eq, abs_lt] at h1
      linarith
    set K : Set (EuclideanSpace ℝ (Fin N)) :=
      {z | r ≤ ‖z - xstar‖ ∧ α * ‖z - xstar‖ ^ 2 ≤ c + 1} with hKdef
    have hKc : IsCompact K := by
      apply Metric.isCompact_of_isClosed_isBounded
      · apply IsClosed.inter
        · exact isClosed_le continuous_const (continuous_id.sub continuous_const).norm
        · exact isClosed_le (continuous_const.mul
            (((continuous_id.sub continuous_const).norm).pow 2)) continuous_const
      · rw [Metric.isBounded_iff_subset_closedBall xstar]
        refine ⟨1 + (c + 1) / α, fun z hz => ?_⟩
        rw [Metric.mem_closedBall, dist_eq_norm]
        have h1 := hz.2
        have h2 : ‖z - xstar‖ ^ 2 ≤ (c + 1) / α := by rw [le_div_iff₀ hα]; linarith
        nlinarith [sq_nonneg (‖z - xstar‖ - 1), norm_nonneg (z - xstar)]
    have hev : ∀ᶠ t in atTop, x t ∈ K := by
      filter_upwards [hc.eventually (lt_mem_nhds (show c / 2 < c by linarith)),
        hc.eventually (gt_mem_nhds (show c < c + 1 by linarith))] with t h1 h2
      refine ⟨?_, ?_⟩
      · by_contra hlt; push Not at hlt; have := hrV _ hlt; linarith
      · have := hVlow (x t - xstar); linarith
    obtain ⟨T, hT⟩ := eventually_atTop.1 hev
    set f : EuclideanSpace ℝ (Fin N) → ℝ := fun z => inner ℝ (gradient V (z - xstar)) (R z)
      with hfdef
    have hfc : Continuous f := (hgc.comp (continuous_id.sub continuous_const)).inner hR
    obtain ⟨z₀, hz₀K, hz₀⟩ := hKc.exists_isMinOn ⟨x T, hT T le_rfl⟩ hfc.continuousOn
    have hm : 0 < f z₀ := by
      apply hpos
      intro h
      have := hz₀K.1
      rw [h, sub_self, norm_zero] at this
      linarith
    apply hnot
    refine Summable.of_norm_bounded_eventually (hs.div_const (f z₀)) ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_ge_atTop T] with t ht
    have h1 : f z₀ ≤ f (x t) := hz₀ (hT t ht)
    rw [Real.norm_of_nonneg (hγpos t).le, le_div_iff₀ hm]
    exact mul_le_mul_of_nonneg_left h1 (hγpos t).le
  · subst hc0
    have hsq : Tendsto (fun t => ‖x t - xstar‖ ^ 2) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t => V (x t - xstar) / α) atTop (𝓝 0) := by
        simpa using hc.div_const α
      refine squeeze_zero (fun t => by positivity) (fun t => ?_) h1
      rw [le_div_iff₀ hα]; have := hVlow (x t - xstar); linarith
    have hn : Tendsto (fun t => ‖x t - xstar‖) atTop (𝓝 0) := by
      have := hsq.sqrt
      simpa [Real.sqrt_sq (norm_nonneg _)] using this
    exact tendsto_iff_norm_sub_tendsto_zero.2 hn
end PJ_F1M
open PolyakJuditsky.Averaging PJ_F1M in
theorem solution {N : ℕ} {Ω : Type*} {m0 : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℕ m0)
    (x₀ xstar : EuclideanSpace ℝ (Fin N)) (γ : ℕ → ℝ)
    (R : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (ξ ξ0 : ℕ → Ω → EuclideanSpace ℝ (Fin N)) (V : EuclideanSpace ℝ (Fin N) → ℝ)
    (G S : Matrix (Fin N) (Fin N) ℝ) (lam : ℝ)
    (hR : Continuous R) (h31 : LyapunovAssumption R xstar V)
    (h32 : LinearizationAssumption R xstar G lam)
    (h33 : NoiseAssumption P ℱ x₀ γ R ξ ξ0 xstar S) (h34 : StepAssumption γ lam) :
    ∀ᵐ ω ∂P, Tendsto (fun t => saIterate x₀ γ R ξ t ω) atTop (𝓝 xstar) := by
  have hV := lyapunov_value_converges P ℱ x₀ xstar γ R ξ ξ0 V G S lam hR h31 h32 h33 h34
  have hD := lyapunov_drift_summable P ℱ x₀ xstar γ R ξ ξ0 V G S lam hR h31 h32 h33 h34
  have hγt := step_size_mul_t_tendsto_top γ ⟨h34.1, h34.2.2.2.1, h34.2.1⟩
  have hnot := not_summable_step γ hγt
  obtain ⟨hVd, lam₁, α, ε, L, hlam₁, hα, hε, hL, hVlow, hLip, hV0, hpos, hloc⟩ := h31
  have hgc : Continuous (gradient V) := by
    have : LipschitzWith ⟨L, hL.le⟩ (gradient V) :=
      LipschitzWith.of_dist_le_mul fun y z => by rw [dist_eq_norm, dist_eq_norm]; exact hLip y z
    exact this.continuous
  filter_upwards [hV, hD] with ω hω hs
  obtain ⟨c, hc⟩ := hω
  exact pathwise (fun t => saIterate x₀ γ R ξ t ω) xstar γ R hR V hVd.continuous hgc α hα hVlow hV0
    hpos (fun t => h34.1 (t + 1) (by omega)) hnot c hc hs
