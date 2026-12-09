-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.barrierProfileNonnegative
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T00:57:11.570699+00:00
-- url     : https://prove2.me/submissions/ae276ef1-da11-4996-9270-1f15e00e2044

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model

open Filter Set MeasureTheory ProbabilityTheory AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (p q : ℝ) (W : ℝ → ℝ) (b : ℝ) (hgb : 0 < parisianDeriv L p q W b)
    (hZ : ∀ y, 0 ≤ parisianScale L p q W y) :
    ∀ y, 0 ≤ barrierProfile L p q W b y := by
  intro y
  unfold barrierProfile
  by_cases h : y ≤ b
  · rw [if_pos h]
    exact div_nonneg (hZ y) hgb.le
  · rw [if_neg h]
    exact add_nonneg (sub_nonneg.mpr (le_of_not_ge h)) (div_nonneg (hZ b) hgb.le)
