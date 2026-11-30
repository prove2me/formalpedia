-- Prove2me | solution 3 for AvramDividend.Classical.avram_gbB100_original_gaussian_fixed_level_occupation_null
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-13T11:40:31.156704+00:00
-- url     : https://prove2.me/submissions/a5fb6cf0-2888-4221-966e-741fd4cb7bad
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_a4.hex_4c.Thm_AvramDividend_Classical_avram_gbB199_original_zerojump_gaussian_FV_semimartingale_preflight
import Theorems.hex_92.hex_da.Thm_AvramDividend_Classical_avram_gbB172_original_zerojump_unboundedvariation_gaussian_sigma_pos
import Theorems.hex_3b.hex_4a.Thm_AvramDividend_Classical_avram_gbB251_adapted_gaussian_martingale_FV_fixed_level_null_occupation
import Theorems.hex_18.hex_94.Thm_AvramDividend_Classical_dividendStrategy_rightLimit_adapted_rightCont
import Theorems.hex_bb.hex_a8.Thm_AvramDividend_Classical_dividendStrategy_rightLimit_rightContinuous
set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory ProbabilityTheory Set Filter Topology AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section

/-- Original Gaussian postpayment reserve fixed-level occupation from adapted finite-variation B251. -/
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (hBV : ¬ X.BoundedVariation) (hν : X.ν = 0)
    (x b : ℝ) (D : ℝ≥0 → Ω → ℝ)
    (hD : IsDividendStrategy 𝓕 D)
    (n : ℕ) (ρ : Ω → ℝ≥0) :
    ∀ᵐ ω ∂P,
      volume {t : ℝ |
        0 < t ∧ t < (n : ℝ) ∧ t < (ρ ω : ℝ) ∧
        x + X.X (Real.toNNReal t) ω -
          rightLimit D (Real.toNNReal t) ω = b} = 0 := by
  letI : IsProbabilityMeasure P := X.isProbability
  have hσ : 0 < X.σ :=
    avram_gbB172_original_zerojump_unboundedvariation_gaussian_sigma_pos
      X hBV hν
  obtain ⟨hM, hQ, hFV, hCont, hAlg⟩ :=
    avram_gbB199_original_zerojump_gaussian_FV_semimartingale_preflight
      X hν x D hD
  have hDAdapt : Adapted 𝓕.rightCont
      (fun t ω => rightLimit D t ω) :=
    dividendStrategy_rightLimit_adapted_rightCont D hD
  have hDright : ∀ ω (t : ℝ≥0),
      ContinuousWithinAt
        (fun s : ℝ≥0 => rightLimit D s ω) (Set.Ici t) t :=
    dividendStrategy_rightLimit_rightContinuous D hD
  exact
    avram_gbB251_adapted_gaussian_martingale_FV_fixed_level_null_occupation
      (𝓕 := 𝓕.rightCont) X.X X.c X.σ hσ hM hQ hCont
      (fun t ω => rightLimit D t ω) hFV hDAdapt hDright x b n ρ
