-- Prove2me | solution 1 for ReputationExit.theorem_2_markov_crossing_C1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T16:00:26.002655+00:00
-- url     : https://prove2.me/submissions/22e635f0-113d-44e0-8d96-d589fb1bbe44

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime
import Theorems.hex_f5.hex_a1.Thm_ReputationExit_theorem_2_markov_crossing_lipschitz
import Theorems.hex_5b.hex_7a.Thm_ReputationExit_c1_prior_regular

set_option autoImplicit false

namespace ReputationExit

open MeasureTheory Set Filter Topology

/-- **Theorem 2, single-crossing step, for `C¹` priors with bounded derivative**: if each prior
`P_τ` is continuously differentiable with bounded derivative and positive at `1/(1+c*)`, the
conclusion of the single-crossing step of Theorem 2 holds. -/
theorem theorem_2_markov_crossing_C1_main (cmax : ℝ) (hcmax : 0 < cmax)
    (kappa q : ℝ → ℝ) (mu cstar : ℝ)
    (hκ : ContinuousOn kappa (Set.Icc 0 cmax) ∧ StrictMonoOn kappa (Set.Icc 0 cmax) ∧
      kappa 0 = 0 ∧ 1 < kappa cmax)
    (hcstar : cstar ≠ 0) (P : ℝ → ℝ → ℝ)
    (hreg : ∀ τ > 0, ContDiff ℝ 1 (P τ) ∧ (∃ M : ℝ, ∀ x, |deriv (P τ) x| ≤ M) ∧
      0 < P τ (1 / (1 + cstar))) :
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
  refine theorem_2_markov_crossing_lipschitz cmax hcmax kappa q mu cstar hκ hcstar P ?_
  intro τ hτ
  obtain ⟨hC, ⟨M, hM⟩, hpos⟩ := hreg τ hτ
  obtain ⟨hl, hs⟩ := c1_prior_regular (P τ) hC hM hpos
  exact ⟨M, _, hl, hs⟩

end ReputationExit

open ReputationExit MeasureTheory Set Filter Topology in
theorem solution (cmax : ℝ) (hcmax : 0 < cmax)
    (kappa q : ℝ → ℝ) (mu cstar : ℝ)
    (hκ : ContinuousOn kappa (Set.Icc 0 cmax) ∧ StrictMonoOn kappa (Set.Icc 0 cmax) ∧
      kappa 0 = 0 ∧ 1 < kappa cmax)
    (hcstar : cstar ≠ 0) (P : ℝ → ℝ → ℝ)
    (hreg : ∀ τ > 0, ContDiff ℝ 1 (P τ) ∧ (∃ M : ℝ, ∀ x, |deriv (P τ) x| ≤ M) ∧
      0 < P τ (1 / (1 + cstar))) :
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
  ReputationExit.theorem_2_markov_crossing_C1_main cmax hcmax kappa q mu cstar hκ hcstar P hreg
