-- Prove2me | solution 1 for GlobalTheory.T.monge_ampere_exhaustion_limit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T01:37:08.452132+00:00
-- url     : https://prove2.me/submissions/fd69afb0-18d3-473a-9dec-77f3cabb191f

import Mathlib
import Definitions.hex_46.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MongeAmpereExhaustionLimit
import Mathlib
import Definitions.hex_ba.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnalyticLogResolution
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_a3.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MongeAmpereExhaustionLimitStatement
import Theorems.hex_f7.hex_92.Thm_GlobalTheory_chartSumInt_lt_top_of_monotone_limit


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions GlobalTheory.LogResInt
open scoped ENNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (d : ℕ) (X : Type) [TopologicalSpace X] (A : FinHolAtlas d X) (n : ℕ) (Y : Type)
    [TopologicalSpace Y] (B : FinHolAtlas n Y) (μ : Y → X) (hμ : HoloMap B A μ) (P : LocPot X)
    (Ψ : ℕ → LocPot X) (O : ℕ → Set X) (a : ℕ → ℝ) (G : Set Y) (g : Y → ℝ≥0∞) (C : ℝ≥0∞),
    (∀ R, IsPotential A (Ψ R)) → (∀ R, IsOpen (O R)) → Monotone O →
    (∀ R x, ∀ y ∈ O R, (Ψ R).φ x y = P.φ x y + a R) → (∀ y ∈ G, ∃ R, μ y ∈ O R) →
    (∀ [MeasurableSpace Y] [BorelSpace Y], Measurable g) → C < ∞ →
    (∀ R, chartSumInt B ((Ψ R).pullback μ hμ.1) Set.univ g ≤ C) →
    chartSumInt B (P.pullback μ hμ.1) G g < ∞ := by
  first | exact @GlobalTheory.chartSumInt_lt_top_of_monotone_limit | exact GlobalTheory.chartSumInt_lt_top_of_monotone_limit | (intros; apply GlobalTheory.chartSumInt_lt_top_of_monotone_limit <;> assumption)
end _root_.GlobalTheory.T
