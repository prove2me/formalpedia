-- Prove2me | solution 1 for ReputationExit.theorem_2_survival_and_failure_log_concave_noise
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T04:51:40.352156+00:00
-- url     : https://prove2.me/submissions/253303ea-ae9a-41d4-b6b9-9aae5219e48c

import Theorems.hex_8c.hex_50.Thm_ReputationExit_theorem_2_part1_survival
import Theorems.hex_ac.hex_08.Thm_ReputationExit_theorem_2_part2
import Theorems.hex_5e.hex_f7.Thm_ReputationExit_assumption_3_log_concave_noise

set_option autoImplicit false

open MeasureTheory Set Filter Topology ReputationExit in
theorem solution (q q' : ℝ → ℝ) (Q Q' : ℝ) (hqc : Continuous q) (hqpos : ∀ e, 0 < q e)
    (hqle : ∀ e, q e ≤ Q) (hqi : Integrable q) (hq1 : ∫ e, q e = 1) (hqs : ∀ e, q (-e) = q e)
    (hqd : ∀ e, HasDerivAt q (q' e) e) (hq'c : Continuous q') (hq'le : ∀ e, |q' e| ≤ Q')
    (hmlr : ∀ u1 u2 d : ℝ, u1 ≤ u2 → 0 ≤ d → q (u2 + d) * q u1 ≤ q (u1 + d) * q u2)
    (cmax : ℝ) (hcmax : 0 < cmax) (kappa : ℝ → ℝ) (mu cstar : ℝ)
    (hκ : ContinuousOn kappa (Set.Icc 0 cmax) ∧ StrictMonoOn kappa (Set.Icc 0 cmax) ∧
      kappa 0 = 0 ∧ 1 < kappa cmax)
    (hcstar : cstar ≠ 0) (hmu : mu ∈ Set.Ioo (0 : ℝ) 1) (P : ℝ → ℝ → ℝ)
    (hprior : ∀ τ > 0, Differentiable ℝ (P τ) ∧ (∀ θ, 0 < P τ θ) ∧ BddAbove (Set.range (P τ)) ∧
      Integrable (P τ) ∧ ∫ θ, P τ θ = 1 ∧ ∀ x, P τ (mu + x) = P τ (mu - x)) :
    ∀ η > 0, ∃ τbar > 0, ∃ ςbar : ℝ → ℝ,
      (∀ τ ∈ Set.Ioo (0 : ℝ) τbar, 0 < ςbar τ) ∧ Tendsto ςbar (𝓝[>] 0) (𝓝 0) ∧
      ∀ τ ∈ Set.Ioo (0 : ℝ) τbar, ∀ ς : ℝ,
        let G : RegimeGame := ⟨cmax, hcmax, kappa, mu, P τ, q⟩
        Integrable (fun θ => (θ - mu) ^ 2 * P τ θ) →
        G.variance = τ → 0 < ς → ς < ςbar τ →
        cstar ∈ G.cstarZero →
        let E := G.toEnv ς {0, cstar} (by simp)
        let cs : E.C := ⟨cstar, by simp [E, RegimeGame.toEnv]⟩
        ∀ p0 ∈ Set.Ioo (0 : ℝ) 1,
          (1 / (1 + cstar) < mu →
            (E.resp (PMF.pure cs)).Nonempty ∧ ∀ π ∈ E.resp (PMF.pure cs), 1 - η < E.surv π cs) ∧
          (mu < 1 / (1 + cstar) →
            (E.seqPayoffs cs 1 p0).Nonempty ∧ (E.markovPayoffs cs 1 p0).Nonempty ∧
            max (E.lowerSeq cs 1 p0) (E.upperMarkov cs 1 p0) < η) := by
  intro η hη
  obtain ⟨τ1, hτ1, ς1, h1pos, h1lim, h1⟩ :=
    theorem_2_part1_survival cmax hcmax kappa q mu cstar hκ hcstar P η hη
  obtain ⟨τ2, hτ2, ς2, h2pos, h2lim, h2⟩ :=
    theorem_2_part2 cmax hcmax kappa q mu cstar hκ hcstar P η hη
  refine ⟨min τ1 τ2, lt_min hτ1 hτ2, fun τ => min (ς1 τ) (ς2 τ), fun τ hτ => ?_,
    by simpa using h1lim.min h2lim, fun τ hτ ς hint hvar hς hςb hc => ?_⟩
  · exact lt_min (h1pos τ ⟨hτ.1, lt_of_lt_of_le hτ.2 (min_le_left _ _)⟩)
      (h2pos τ ⟨hτ.1, lt_of_lt_of_le hτ.2 (min_le_right _ _)⟩)
  have hτa : τ ∈ Set.Ioo (0 : ℝ) τ1 := ⟨hτ.1, lt_of_lt_of_le hτ.2 (min_le_left _ _)⟩
  have hτb : τ ∈ Set.Ioo (0 : ℝ) τ2 := ⟨hτ.1, lt_of_lt_of_le hτ.2 (min_le_right _ _)⟩
  obtain ⟨hd, hpos, hbdd, hi, hone, hsymm⟩ := hprior τ hτ.1
  have hA3 := (assumption_3_log_concave_noise q q' Q Q' hqc hqpos hqle hqi hq1 hqs hqd hq'c hq'le
    hmlr cmax hcmax kappa (P τ) mu ς hς).2 ⟨hd, hpos, hbdd, hi, hone, hsymm, hmu⟩
  intro E cs p0 hp0
  exact ⟨h1 τ hτa ς hA3 hint hvar hς (lt_of_lt_of_le hςb (min_le_left _ _)) hc p0 hp0,
    h2 τ hτb ς hA3 hint hvar hς (lt_of_lt_of_le hςb (min_le_right _ _)) hc p0 hp0⟩

