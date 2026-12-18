-- Prove2me | solution 1 for ReputationExit.theorem_2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T10:03:53.874807+00:00
-- url     : https://prove2.me/submissions/a0d0b6ba-3c12-4483-9c7f-a25b43e10952
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_9f.hex_e1.Thm_ReputationExit_theorem_2_part1_markov
import Theorems.hex_8c.hex_50.Thm_ReputationExit_theorem_2_part1_survival
import Theorems.hex_ac.hex_08.Thm_ReputationExit_theorem_2_part2

set_option autoImplicit false

open ReputationExit Filter MeasureTheory Set Topology

theorem solution (cmax : ℝ) (hcmax : 0 < cmax) (kappa q : ℝ → ℝ) (mu cstar : ℝ)
    (hκ : ContinuousOn kappa (Set.Icc 0 cmax) ∧ StrictMonoOn kappa (Set.Icc 0 cmax) ∧
      kappa 0 = 0 ∧ 1 < kappa cmax)
    (hcstar : cstar ≠ 0) (P : ℝ → ℝ → ℝ) :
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
  intro η hη
  obtain ⟨τ1, hτ1, ς1, hς1p, hς1t, h1⟩ :=
    ReputationExit.theorem_2_part1_markov cmax hcmax kappa q mu cstar hκ hcstar P η hη
  obtain ⟨τ2, hτ2, ς2, hς2p, hς2t, h2⟩ :=
    ReputationExit.theorem_2_part1_survival cmax hcmax kappa q mu cstar hκ hcstar P η hη
  obtain ⟨τ3, hτ3, ς3, hς3p, hς3t, h3⟩ :=
    ReputationExit.theorem_2_part2 cmax hcmax kappa q mu cstar hκ hcstar P η hη
  refine ⟨min τ1 (min τ2 τ3), lt_min hτ1 (lt_min hτ2 hτ3),
    fun τ => min (ς1 τ) (min (ς2 τ) (ς3 τ)), fun τ hτ => ?_, ?_, ?_⟩
  · have hτa : τ ∈ Set.Ioo (0 : ℝ) τ1 := ⟨hτ.1, lt_of_lt_of_le hτ.2 (min_le_left _ _)⟩
    have hτb : τ ∈ Set.Ioo (0 : ℝ) τ2 :=
      ⟨hτ.1, lt_of_lt_of_le hτ.2 ((min_le_right _ _).trans (min_le_left _ _))⟩
    have hτc : τ ∈ Set.Ioo (0 : ℝ) τ3 :=
      ⟨hτ.1, lt_of_lt_of_le hτ.2 ((min_le_right _ _).trans (min_le_right _ _))⟩
    exact lt_min (hς1p τ hτa) (lt_min (hς2p τ hτb) (hς3p τ hτc))
  · have := hς1t.min (hς2t.min hς3t)
    simpa using this
  · intro τ hτ ς G hA3 hvar hV hς0 hςb hcz E cs p0 hp0
    have hτa : τ ∈ Set.Ioo (0 : ℝ) τ1 := ⟨hτ.1, lt_of_lt_of_le hτ.2 (min_le_left _ _)⟩
    have hτb : τ ∈ Set.Ioo (0 : ℝ) τ2 :=
      ⟨hτ.1, lt_of_lt_of_le hτ.2 ((min_le_right _ _).trans (min_le_left _ _))⟩
    have hτc : τ ∈ Set.Ioo (0 : ℝ) τ3 :=
      ⟨hτ.1, lt_of_lt_of_le hτ.2 ((min_le_right _ _).trans (min_le_right _ _))⟩
    have a := h1 τ hτa ς hA3 hvar hV hς0 (lt_of_lt_of_le hςb (min_le_left _ _)) hcz p0 hp0
    have b := h2 τ hτb ς hA3 hvar hV hς0
      (lt_of_lt_of_le hςb ((min_le_right _ _).trans (min_le_left _ _))) hcz p0 hp0
    have c := h3 τ hτc ς hA3 hvar hV hς0
      (lt_of_lt_of_le hςb ((min_le_right _ _).trans (min_le_right _ _))) hcz p0 hp0
    exact ⟨fun hlt => ⟨(a hlt).1, (a hlt).2, (b hlt).1, (b hlt).2⟩, c⟩
