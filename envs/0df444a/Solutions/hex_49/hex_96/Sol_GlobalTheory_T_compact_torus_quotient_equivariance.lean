-- Prove2me | solution 1 for GlobalTheory.T.compact_torus_quotient_equivariance
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:55:10.506345+00:00
-- url     : https://prove2.me/submissions/da9b3c67-6f47-42b0-8c70-f78fa08b6301

import Mathlib
import Definitions.hex_5c.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactTorusQuotientEquivariance
import Mathlib
import Definitions.hex_cb.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordMeasure
import Definitions.hex_38.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactTorusQuotientEquivarianceStatement
import Theorems.hex_1f.hex_62.Thm_GlobalTheory_ParabolicCoord_integral_weight_mul_coordMeasure


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped NNReal ENNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (K : Type) [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [SecondCountableTopology K]
    [T2Space K] [MeasurableSpace K] [BorelSpace K]
    (T : Type) [CommGroup T] [TopologicalSpace T] [IsTopologicalGroup T] [LocallyCompactSpace T] [SecondCountableTopology T]
    [T2Space T] [MeasurableSpace T] [BorelSpace T]
    (Q : Subgroup G) (κ : K →* G) (m : T →* G) (δ : T →* ℝ≥0) (μK : Measure K) (μT : Measure T) (μQ : Measure Q),
    IsClosed (Q : Set G) → Continuous κ → Topology.IsClosedEmbedding m → Continuous δ → μK.IsHaarMeasure → μT.IsHaarMeasure → μQ.IsHaarMeasure →
    ∀ β : G → ℝ≥0, Measurable β → (∀ x, ∫⁻ q : Q, (β (q * x) : ℝ≥0∞) ∂μQ = 1) →
    ∀ f : G → ℂ, Continuous f → (∀ q ∈ Q, ∀ x, f (q * x) = f x) →
    ∀ g, Integrable (fun p : K × T => f ((m p.2)⁻¹ * κ p.1 * g) * ((δ p.2 : ℝ) : ℂ)) (μK.prod μT) →
    ∫ x, ((β (x * g) : ℝ) : ℂ) * f (x * g) ∂(GlobalTheory.ParabolicCoord.coordMeasure Q κ m δ μQ μT μK) = ∫ k, ∫ t, f ((m t)⁻¹ * κ k * g) * ((δ t : ℝ) : ℂ) ∂μT ∂μK := by
  first | exact @GlobalTheory.ParabolicCoord.integral_weight_mul_coordMeasure | exact GlobalTheory.ParabolicCoord.integral_weight_mul_coordMeasure | (intros; apply GlobalTheory.ParabolicCoord.integral_weight_mul_coordMeasure <;> assumption)
end _root_.GlobalTheory.T
