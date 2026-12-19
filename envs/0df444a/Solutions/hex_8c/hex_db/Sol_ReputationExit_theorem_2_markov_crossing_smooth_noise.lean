-- Prove2me | solution 1 for ReputationExit.theorem_2_markov_crossing_smooth_noise
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T05:32:01.861106+00:00
-- url     : https://prove2.me/submissions/b4ab123c-2788-4f51-ac80-d620ed2ef5d5

import Theorems.hex_57.hex_e1.Thm_ReputationExit_single_crossing_smooth_noise
import Theorems.hex_c8.hex_35.Thm_ReputationExit_assumption_3_prior_differentiable

set_option autoImplicit false

namespace ReputationExit.WSN

open MeasureTheory Set Filter Topology

lemma cstarZero_nonneg' (G : RegimeGame) {c : ℝ} (hc : c ∈ G.cstarZero) : 0 ≤ c := by
  obtain ⟨ςn, cn, -, hcn, hlim⟩ := hc
  refine ge_of_tendsto hlim (Eventually.of_forall (fun k => ?_))
  obtain ⟨x, -, hx⟩ := hcn k
  rw [← hx]
  exact x.2.1

theorem main (cmax : ℝ) (hcmax : 0 < cmax) (kappa q : ℝ → ℝ)
    (mu cstar : ℝ)
    (hκ : ContinuousOn kappa (Set.Icc 0 cmax) ∧ StrictMonoOn kappa (Set.Icc 0 cmax) ∧
      kappa 0 = 0 ∧ 1 < kappa cmax)
    (hcstar : cstar ≠ 0) (P : ℝ → ℝ → ℝ)
    (q' : ℝ → ℝ) (hqd : ∀ w, HasDerivAt q (q' w) w) (A : ℝ)
    (hqA : ∀ w, q w * (1 + w ^ 2) ^ 2 ≤ A) (hq'A : ∀ w, |q' w| * (1 + w ^ 2) ^ 2 ≤ A) :
    ∃ τbar > 0, ∃ ςbar : ℝ → ℝ,
      (∀ τ ∈ Set.Ioo (0 : ℝ) τbar, 0 < ςbar τ) ∧ Tendsto ςbar (𝓝[>] 0) (𝓝 0) ∧
      ∀ τ ∈ Set.Ioo (0 : ℝ) τbar, ∀ ς : ℝ,
        let G : RegimeGame := ⟨cmax, hcmax, kappa, mu, P τ, q⟩
        G.Assumption3 ς → Integrable (fun θ => (θ - mu) ^ 2 * P τ θ) →
        G.variance = τ → 0 < ς → ς < ςbar τ →
        cstar ∈ G.cstarZero →
        (1 / (1 + cstar) < mu → ∃ xs : ℝ,
          (∀ y < xs, 0 < G.gain ς cstar (RegimeGame.cutoff y).1 y) ∧
          (∀ y, xs < y → G.gain ς cstar (RegimeGame.cutoff y).1 y < 0)) := by
  classical
  let Gt : ℝ → RegimeGame := fun τ => ⟨cmax, hcmax, kappa, mu, P τ, q⟩
  have hex : ∀ τ, 0 < cstar → (∃ ς > 0, (Gt τ).Assumption3 ς) →
      ∃ ς0 > 0, ∀ ς ∈ Set.Ioo (0 : ℝ) ς0, (Gt τ).Assumption3 ς → ∃ xs : ℝ,
        (∀ y < xs, 0 < (Gt τ).gain ς cstar (RegimeGame.cutoff y).1 y) ∧
        (∀ y, xs < y → (Gt τ).gain ς cstar (RegimeGame.cutoff y).1 y < 0) := by
    intro τ hc hE
    obtain ⟨ς', hς', h⟩ := hE
    have hdiff := (assumption_3_prior_differentiable (Gt τ) hς' h
      (fun w => (hqd w).differentiableAt)).1
    have hpd : HasDerivAt (Gt τ).p (deriv (Gt τ).p (1 / (1 + cstar))) (1 / (1 + cstar)) :=
      (hdiff (1 / (1 + cstar))).hasDerivAt
    exact single_crossing_smooth_noise (Gt τ) h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1
      h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.1 q' hqd hqA hq'A hc hpd
  let ς0 : ℝ → ℝ := fun τ =>
    if h : 0 < cstar ∧ (∃ ς > 0, (Gt τ).Assumption3 ς) then Classical.choose (hex τ h.1 h.2)
    else 1
  have hς0pos : ∀ τ, 0 < ς0 τ := by
    intro τ
    simp only [ς0]
    split_ifs with h
    · exact (Classical.choose_spec (hex τ h.1 h.2)).1
    · exact one_pos
  refine ⟨1, one_pos, fun τ => min τ (ς0 τ), fun τ hτ => lt_min hτ.1 (hς0pos τ), ?_, ?_⟩
  · have h1 : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds
      (continuous_id.tendsto' 0 0 rfl)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with τ hτ
      exact (lt_min hτ (hς0pos τ)).le
    · exact Eventually.of_forall (fun τ => min_le_left _ _)
  · intro τ hτ ς G hA3 _ _ hς hςlt hcz _
    have hc : 0 < cstar := lt_of_le_of_ne (cstarZero_nonneg' G hcz) (Ne.symm hcstar)
    have hh : 0 < cstar ∧ (∃ ς > 0, (Gt τ).Assumption3 ς) := ⟨hc, ς, hς, hA3⟩
    have hlt : ς < ς0 τ := lt_of_lt_of_le hςlt (min_le_right _ _)
    simp only [ς0, dif_pos hh] at hlt
    exact (Classical.choose_spec (hex τ hh.1 hh.2)).2 ς ⟨hς, hlt⟩ hA3

end ReputationExit.WSN

open MeasureTheory Set Filter Topology ReputationExit in
theorem solution (cmax : ℝ) (hcmax : 0 < cmax) (kappa q : ℝ → ℝ)
    (mu cstar : ℝ)
    (hκ : ContinuousOn kappa (Set.Icc 0 cmax) ∧ StrictMonoOn kappa (Set.Icc 0 cmax) ∧
      kappa 0 = 0 ∧ 1 < kappa cmax)
    (hcstar : cstar ≠ 0) (P : ℝ → ℝ → ℝ)
    (q' : ℝ → ℝ) (hqd : ∀ w, HasDerivAt q (q' w) w) (A : ℝ)
    (hqA : ∀ w, q w * (1 + w ^ 2) ^ 2 ≤ A) (hq'A : ∀ w, |q' w| * (1 + w ^ 2) ^ 2 ≤ A) :
    ∃ τbar > 0, ∃ ςbar : ℝ → ℝ,
      (∀ τ ∈ Set.Ioo (0 : ℝ) τbar, 0 < ςbar τ) ∧ Tendsto ςbar (𝓝[>] 0) (𝓝 0) ∧
      ∀ τ ∈ Set.Ioo (0 : ℝ) τbar, ∀ ς : ℝ,
        let G : RegimeGame := ⟨cmax, hcmax, kappa, mu, P τ, q⟩
        G.Assumption3 ς → Integrable (fun θ => (θ - mu) ^ 2 * P τ θ) →
        G.variance = τ → 0 < ς → ς < ςbar τ →
        cstar ∈ G.cstarZero →
        (1 / (1 + cstar) < mu → ∃ xs : ℝ,
          (∀ y < xs, 0 < G.gain ς cstar (RegimeGame.cutoff y).1 y) ∧
          (∀ y, xs < y → G.gain ς cstar (RegimeGame.cutoff y).1 y < 0)) :=
  ReputationExit.WSN.main cmax hcmax kappa q mu cstar hκ hcstar P q' hqd A hqA hq'A
