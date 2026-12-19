-- Prove2me | solution 1 for ReputationExit.theorem_2_lipschitz_prior_smooth_cost
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T21:19:50.370544+00:00
-- url     : https://prove2.me/submissions/03c2996a-4f10-4b6d-a593-7e75baae44c3

import Theorems.hex_e1.hex_fd.Thm_ReputationExit_theorem_2_lipschitz_prior
import Theorems.hex_87.hex_08.Thm_ReputationExit_footnote_22_cstar_ne_zero

set_option autoImplicit false



namespace ReputationExit.T2LSAux

open Filter MeasureTheory Set Topology

theorem main (cmax : ℝ) (hcmax : 0 < cmax) (kappa q : ℝ → ℝ) (mu cstar : ℝ)
    (hκ : ContinuousOn kappa (Set.Icc 0 cmax) ∧ StrictMonoOn kappa (Set.Icc 0 cmax) ∧
      kappa 0 = 0 ∧ 1 < kappa cmax)
    (hκ' : HasDerivAt kappa 0 0) (P : ℝ → ℝ → ℝ)
    (hreg : ∀ τ > 0, ∃ Lp b : ℝ,
      (∀ s t, |P τ s - P τ t| ≤ Lp * |s - t|) ∧
      HasStrictDerivAt (fun θ => Real.log (P τ θ)) b (1 / (1 + cstar)))
    (hA3all : ∀ τ > 0, ∃ ς1 > 0, ∀ ς ∈ Set.Ioo (0 : ℝ) ς1,
      (⟨cmax, hcmax, kappa, mu, P τ, q⟩ : RegimeGame).Assumption3 ς) :
    ∀ η > 0, ∃ τbar > 0, ∃ ςbar : ℝ → ℝ,
      (∀ τ ∈ Set.Ioo (0 : ℝ) τbar, 0 < ςbar τ) ∧ Tendsto ςbar (𝓝[>] 0) (𝓝 0) ∧
      ∀ τ ∈ Set.Ioo (0 : ℝ) τbar, ∀ ς : ℝ,
        let G : RegimeGame := ⟨cmax, hcmax, kappa, mu, P τ, q⟩
        G.Assumption3 ς → Integrable (fun θ => (θ - mu) ^ 2 * P τ θ) →
        G.variance = τ → 0 < ς → ς < ςbar τ →
        cstar ∈ G.cstarZero →
        let E := G.toEnv ς {0, cstar} (by simp)
        let cs : E.C := ⟨cstar, by simp [E, RegimeGame.toEnv]⟩
        ∀ p0 ∈ Set.Ioo (0 : ℝ) 1,
          (1 / (1 + cstar) < mu →
            (E.markovPayoffs cs 1 p0).Nonempty ∧
            E.lowerMarkov cs 1 p0 = E.upperStackelberg 1 ∧
            (E.resp (PMF.pure cs)).Nonempty ∧ ∀ π ∈ E.resp (PMF.pure cs), 1 - η < E.surv π cs) ∧
          (mu < 1 / (1 + cstar) →
            (E.seqPayoffs cs 1 p0).Nonempty ∧ (E.markovPayoffs cs 1 p0).Nonempty ∧
            max (E.lowerSeq cs 1 p0) (E.upperMarkov cs 1 p0) < η) := by
  by_cases hc : cstar = 0
  · intro η _
    refine ⟨1, one_pos, fun τ => τ, fun τ hτ => hτ.1,
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id, ?_⟩
    intro τ hτ ς G _ _ _ _ _ hcz
    exfalso
    obtain ⟨ς1, hς1, h⟩ := hA3all τ hτ.1
    exact (ReputationExit.footnote_22_cstar_ne_zero G hκ hκ' ς1 hς1 h).1 cstar hcz hc
  · exact ReputationExit.theorem_2_lipschitz_prior cmax hcmax kappa q mu cstar hκ hc P hreg

end ReputationExit.T2LSAux


open Filter MeasureTheory Set Topology ReputationExit in
theorem solution (cmax : ℝ) (hcmax : 0 < cmax) (kappa q : ℝ → ℝ) (mu cstar : ℝ)
    (hκ : ContinuousOn kappa (Set.Icc 0 cmax) ∧ StrictMonoOn kappa (Set.Icc 0 cmax) ∧
      kappa 0 = 0 ∧ 1 < kappa cmax)
    (hκ' : HasDerivAt kappa 0 0) (P : ℝ → ℝ → ℝ)
    (hreg : ∀ τ > 0, ∃ Lp b : ℝ,
      (∀ s t, |P τ s - P τ t| ≤ Lp * |s - t|) ∧
      HasStrictDerivAt (fun θ => Real.log (P τ θ)) b (1 / (1 + cstar)))
    (hA3all : ∀ τ > 0, ∃ ς1 > 0, ∀ ς ∈ Set.Ioo (0 : ℝ) ς1,
      (⟨cmax, hcmax, kappa, mu, P τ, q⟩ : RegimeGame).Assumption3 ς) :
    ∀ η > 0, ∃ τbar > 0, ∃ ςbar : ℝ → ℝ,
      (∀ τ ∈ Set.Ioo (0 : ℝ) τbar, 0 < ςbar τ) ∧ Tendsto ςbar (𝓝[>] 0) (𝓝 0) ∧
      ∀ τ ∈ Set.Ioo (0 : ℝ) τbar, ∀ ς : ℝ,
        let G : RegimeGame := ⟨cmax, hcmax, kappa, mu, P τ, q⟩
        G.Assumption3 ς → Integrable (fun θ => (θ - mu) ^ 2 * P τ θ) →
        G.variance = τ → 0 < ς → ς < ςbar τ →
        cstar ∈ G.cstarZero →
        let E := G.toEnv ς {0, cstar} (by simp)
        let cs : E.C := ⟨cstar, by simp [E, RegimeGame.toEnv]⟩
        ∀ p0 ∈ Set.Ioo (0 : ℝ) 1,
          (1 / (1 + cstar) < mu →
            (E.markovPayoffs cs 1 p0).Nonempty ∧
            E.lowerMarkov cs 1 p0 = E.upperStackelberg 1 ∧
            (E.resp (PMF.pure cs)).Nonempty ∧ ∀ π ∈ E.resp (PMF.pure cs), 1 - η < E.surv π cs) ∧
          (mu < 1 / (1 + cstar) →
            (E.seqPayoffs cs 1 p0).Nonempty ∧ (E.markovPayoffs cs 1 p0).Nonempty ∧
            max (E.lowerSeq cs 1 p0) (E.upperMarkov cs 1 p0) < η) :=
  ReputationExit.T2LSAux.main cmax hcmax kappa q mu cstar hκ hκ' P hreg hA3all
