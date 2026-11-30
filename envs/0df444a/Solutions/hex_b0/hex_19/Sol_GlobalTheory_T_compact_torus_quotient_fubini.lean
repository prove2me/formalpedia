-- Prove2me | solution 1 for GlobalTheory.T.compact_torus_quotient_fubini
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:06:28.063137+00:00
-- url     : https://prove2.me/submissions/5b761269-9361-4f81-928d-9a1de1841cca

import Mathlib
import Definitions.hex_de.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactTorusQuotientFubini
import Mathlib
import Definitions.hex_cb.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordMeasure
import Definitions.hex_ce.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactTorusQuotientFubiniStatement
import Theorems.hex_3e.hex_b4.Thm_GlobalTheory_ParabolicCoord_coordMeasure_isFiniteMeasureOnCompacts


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
    ∀ hn : (∀ t, ∀ q ∈ Q, (m t)⁻¹ * q * m t ∈ Q),
    (∀ t, m t ∈ Q → t = 1) →
    IsClosed {x : G | ∃ q ∈ Q, ∃ t, x = q * m t} →
    (∀ x : G, ∃ q ∈ Q, ∃ t k, x = q * (m t)⁻¹ * κ k) →
    IsFiniteMeasureOnCompacts (GlobalTheory.ParabolicCoord.coordMeasure Q κ m δ μQ μT μK) := by
  first | exact @GlobalTheory.ParabolicCoord.coordMeasure_isFiniteMeasureOnCompacts | exact GlobalTheory.ParabolicCoord.coordMeasure_isFiniteMeasureOnCompacts | (intros; apply GlobalTheory.ParabolicCoord.coordMeasure_isFiniteMeasureOnCompacts <;> assumption)
end _root_.GlobalTheory.T
