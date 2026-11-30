-- Prove2me | solution 1 for GlobalTheory.T.iwasawa_haar_integral_formula
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:27:25.851134+00:00
-- url     : https://prove2.me/submissions/6556208f-fb32-49af-a92d-9422561a283b

import Mathlib
import Definitions.hex_cc.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IwasawaHaarIntegralFormula
import Mathlib
import Definitions.hex_56.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IwasawaHaarIntegralFormulaStatement
import Theorems.hex_70.hex_f4.Thm_GlobalTheory_IwasawaAbs_kIntegral_mul_right_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped NNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (G Kt : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G] [Group Kt] [TopologicalSpace Kt]
    [IsTopologicalGroup Kt] [CompactSpace Kt] [T2Space Kt] [MeasurableSpace Kt] [BorelSpace Kt]
    (ι : Kt →* G) (P : Subgroup G) (μG : Measure G) (μP : Measure P) (μK : Measure Kt) (δ : P → ℝ≥0),
    Continuous ι → Function.Injective ι → IsClosed (P : Set G) → μG.IsHaarMeasure → μP.IsHaarMeasure →
    μK.IsHaarMeasure → (∀ h : G, μG.map (· * h) = μG) → (∀ p : P, μP.map (· * p) = δ p • μP) →
    (∀ g : G, ∃ p ∈ P, ∃ k : Kt, g = p * ι k) → ∀ Ψ : G → ℂ,
    (∀ g : G, Integrable (fun k => Ψ (ι k * g)) μK) → (∀ (p : P) (g : G), Ψ (p * g) = (δ p : ℂ) * Ψ g) →
    ∀ g : G, ∫ k, Ψ (ι k * g) ∂μK = ∫ k, Ψ (ι k) ∂μK := by
  first | exact @GlobalTheory.IwasawaAbs.kIntegral_mul_right_eq | exact GlobalTheory.IwasawaAbs.kIntegral_mul_right_eq | (intros; apply GlobalTheory.IwasawaAbs.kIntegral_mul_right_eq <;> assumption)
end _root_.GlobalTheory.T
