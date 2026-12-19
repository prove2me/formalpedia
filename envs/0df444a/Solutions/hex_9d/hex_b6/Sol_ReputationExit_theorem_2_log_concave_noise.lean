-- Prove2me | solution 1 for ReputationExit.theorem_2_log_concave_noise
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T04:42:01.584687+00:00
-- url     : https://prove2.me/submissions/0d1e9b63-e5c2-432c-8a9b-f2b255d61ebd

import Theorems.hex_be.hex_c4.Thm_ReputationExit_theorem_2_c1_prior
import Theorems.hex_5e.hex_f7.Thm_ReputationExit_assumption_3_log_concave_noise

set_option autoImplicit false

open Filter MeasureTheory Set Topology ReputationExit in
theorem solution (q q' : ℝ → ℝ) (Q Q' : ℝ) (hqc : Continuous q) (hqpos : ∀ e, 0 < q e)
    (hqle : ∀ e, q e ≤ Q) (hqi : Integrable q) (hq1 : ∫ e, q e = 1) (hqs : ∀ e, q (-e) = q e)
    (hqd : ∀ e, HasDerivAt q (q' e) e) (hq'c : Continuous q') (hq'le : ∀ e, |q' e| ≤ Q')
    (hmlr : ∀ u1 u2 d : ℝ, u1 ≤ u2 → 0 ≤ d → q (u2 + d) * q u1 ≤ q (u1 + d) * q u2)
    (cmax : ℝ) (hcmax : 0 < cmax) (kappa : ℝ → ℝ) (mu cstar : ℝ)
    (hκ : ContinuousOn kappa (Set.Icc 0 cmax) ∧ StrictMonoOn kappa (Set.Icc 0 cmax) ∧
      kappa 0 = 0 ∧ 1 < kappa cmax)
    (hcstar : cstar ≠ 0) (hmu : mu ∈ Set.Ioo (0 : ℝ) 1) (P : ℝ → ℝ → ℝ)
    (hreg : ∀ τ > 0, ContDiff ℝ 1 (P τ) ∧ (∃ M : ℝ, ∀ x, |deriv (P τ) x| ≤ M) ∧
      0 < P τ (1 / (1 + cstar)))
    (hprior : ∀ τ > 0, (∀ θ, 0 < P τ θ) ∧ BddAbove (Set.range (P τ)) ∧ Integrable (P τ) ∧
      ∫ θ, P τ θ = 1 ∧ ∀ x, P τ (mu + x) = P τ (mu - x)) :
    ∀ η > 0, ∃ τbar > 0, ∃ ςbar : ℝ → ℝ,
      (∀ τ ∈ Set.Ioo (0 : ℝ) τbar, 0 < ςbar τ) ∧ Tendsto ςbar (𝓝[>] 0) (𝓝 0) ∧
      ∀ τ ∈ Set.Ioo (0 : ℝ) τbar, ∀ ς : ℝ,
        let G : RegimeGame :=
          ⟨cmax, hcmax, kappa, mu, P τ, q⟩
        Integrable (fun θ => (θ - mu) ^ 2 * P τ θ) →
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
  intro η hη
  obtain ⟨τbar, hτbar, ςbar, h1, h2, h3⟩ :=
    theorem_2_c1_prior cmax hcmax kappa q mu cstar hκ
      hcstar P hreg η hη
  refine ⟨τbar, hτbar, ςbar, h1, h2, fun τ hτ ς hint hvar hς hςb hc => ?_⟩
  have hτ0 : τ > 0 := hτ.1
  obtain ⟨hp, -, -⟩ := hreg τ hτ0
  obtain ⟨hpos, hbdd, hi, hone, hsymm⟩ := hprior τ hτ0
  have hA3 := (assumption_3_log_concave_noise q q' Q Q' hqc hqpos hqle hqi hq1 hqs hqd hq'c hq'le hmlr cmax hcmax kappa (P τ) mu ς hς).2
    ⟨hp.differentiable one_ne_zero, hpos, hbdd, hi, hone, hsymm, hmu⟩
  exact h3 τ hτ ς hA3 hint hvar hς hςb hc

