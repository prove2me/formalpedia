-- Prove2me | solution 1 for Renaud2019.Parisian.lemma1V2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T03:08:57.112972+00:00
-- url     : https://prove2.me/submissions/8201345b-5b05-4770-a614-bcc4a218352d

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_9b.hex_69.Thm_Renaud2019_Parisian_Bridges_verificationFromSmoothSuperCandidateApprox
import Theorems.hex_d2.hex_77.Thm_Renaud2019_Parisian_Bridges_verificationSmoothApproxOfRegular
import Theorems.hex_ad.hex_f5.Thm_Renaud2019_Parisian_Bridges_fundedDividendIntegrableBV
import Theorems.hex_9f.hex_35.Thm_Renaud2019_Parisian_Bridges_fundedDividendIntegrable

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open Renaud2019.Parisian Renaud2019.Parisian.Bridges
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : UsualRiskModel L)
    (p q : ℝ) (hp : 0 < p) (hq : 0 ≤ q)
    (f : ℝ → ℝ) (D : ℝ → ℝ≥0 → Ω → ℝ)
    (hD : RealisesValue L p q f D)
    (hreg : VerificationRegular L f)
    (hgen : ∀ x : ℝ, (x ≠ 0 ∨ 0 < L.σ ∨ L.BoundedVariation) →
      killedGenerator L p q f x ≤ 0)
    (hgrad : ∀ x > 0, 1 ≤ deriv f x) :
    ∀ x : ℝ, clockPolicyValue L p q x (D x) = optimalValue L p q x := by
  apply verificationFromSmoothSuperCandidateApprox L hL p q hp hq f D hD ?_
    (verificationSmoothApproxOfRegular L p q hp.le hq f hreg hD.1 hgen hgrad)
  intro x D' hD' t
  by_cases h : L.BoundedVariation
  · exact fundedDividendIntegrableBV L h x D' hD' t
  · exact fundedDividendIntegrable L h x D' hD' t
