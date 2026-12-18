-- Prove2me | solution 1 for ReputationExit.theorem_2_part1_markov
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T10:33:55.51613+00:00
-- url     : https://prove2.me/submissions/7507f179-c8e7-46b2-853d-75b1de47a26a
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_d9.hex_5b.Thm_ReputationExit_theorem_2_markov_pooling
import Theorems.hex_67.hex_80.Thm_ReputationExit_theorem_2_markov_unique

set_option autoImplicit false

open ReputationExit Filter MeasureTheory Set Topology

theorem solution (cmax : ℝ) (hcmax : 0 < cmax) (kappa q : ℝ → ℝ)
    (mu cstar : ℝ)
    (hκ : ContinuousOn kappa (Set.Icc 0 cmax) ∧ StrictMonoOn kappa (Set.Icc 0 cmax) ∧
      kappa 0 = 0 ∧ 1 < kappa cmax)
    (hcstar : cstar ≠ 0) (P : ℝ → ℝ → ℝ) :
    ∀ η > (0 : ℝ), ∃ τbar > 0, ∃ ςbar : ℝ → ℝ,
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
            (E.markovPayoffs cs 1 p0).Nonempty ∧ E.lowerMarkov cs 1 p0 = E.upperStackelberg 1) := by
  intro η _
  obtain ⟨τ1, hτ1, ς1, hς1p, hς1t, h1⟩ :=
    ReputationExit.theorem_2_markov_pooling cmax hcmax kappa q mu cstar hκ hcstar P
  obtain ⟨τ2, hτ2, ς2, hς2p, hς2t, h2⟩ :=
    ReputationExit.theorem_2_markov_unique cmax hcmax kappa q mu cstar hκ hcstar P
  refine ⟨min τ1 τ2, lt_min hτ1 hτ2, fun τ => min (ς1 τ) (ς2 τ), fun τ hτ => ?_, ?_, ?_⟩
  · exact lt_min (hς1p τ ⟨hτ.1, lt_of_lt_of_le hτ.2 (min_le_left _ _)⟩)
      (hς2p τ ⟨hτ.1, lt_of_lt_of_le hτ.2 (min_le_right _ _)⟩)
  · have := hς1t.min hς2t
    simpa using this
  · intro τ hτ ς G hA3 hvar hV hς0 hςb hcz E cs p0 hp0 hlt
    have hτa : τ ∈ Set.Ioo (0 : ℝ) τ1 := ⟨hτ.1, lt_of_lt_of_le hτ.2 (min_le_left _ _)⟩
    have hτb : τ ∈ Set.Ioo (0 : ℝ) τ2 := ⟨hτ.1, lt_of_lt_of_le hτ.2 (min_le_right _ _)⟩
    obtain ⟨hne, hset, hst⟩ := h1 τ hτa ς hA3 hvar hV hς0
      (lt_of_lt_of_le hςb (min_le_left _ _)) hcz p0 hp0 hlt
    have hu := h2 τ hτb ς hA3 hvar hV hς0 (lt_of_lt_of_le hςb (min_le_right _ _)) hcz hlt
    refine ⟨hne, ?_⟩
    unfold Env.lowerMarkov
    rw [hset, hst, ← hu]
    rfl
