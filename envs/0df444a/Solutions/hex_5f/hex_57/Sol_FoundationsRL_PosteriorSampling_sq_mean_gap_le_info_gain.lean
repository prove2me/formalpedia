-- Prove2me | solution 1 for FoundationsRL.PosteriorSampling.sq_mean_gap_le_info_gain
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T06:47:55.39915+00:00
-- url     : https://prove2.me/submissions/4dbcfd1a-21a3-42ce-8a72-87e189060fa6

import Theorems.hex_35.hex_de.Thm_FoundationsRL_PosteriorSampling_sq_mean_gap_le_rewardInfoGain
import Theorems.hex_64.hex_d1.Thm_FoundationsRL_PosteriorSampling_rewardInfoGain_eq_posteriorInfoGain

open MeasureTheory ProbabilityTheory BanditAlgorithm InformationTheory FoundationsRL.PosteriorSampling
open scoped ENNReal

theorem solution {A : ℕ} [NeZero A]
    (μ : Measure (BanditModel A)) [IsProbabilityMeasure μ] (sel : OptimalSelection A)
    (hμ : RewardsInUnitInterval μ) (π : BanditPolicy A) (T : ℕ)
    (hπ : IsPosteriorSampling μ sel π T) (t : ℕ) (ht : t < T) :
    ∀ᵐ h ∂histLaw μ π t,
      ENNReal.ofReal (∑ a, ∑ a', (π.select t h {a}).toReal * (π.select t h {a'}).toReal *
          (postMeanGiven μ sel π t h a' a - postMean μ sel π t h a) ^ 2) ≤
        rewardInfoGain μ sel π t h ∧
      rewardInfoGain μ sel π t h = posteriorInfoGain μ sel π t h := by
  filter_upwards [sq_mean_gap_le_rewardInfoGain μ sel hμ π T hπ t ht,
    rewardInfoGain_eq_posteriorInfoGain μ sel π t] with h h1 h2
  exact ⟨h1, h2⟩
