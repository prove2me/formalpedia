-- Prove2me | solution 1 for MultiProjectiveCoordinates.exists_field_hom_on_open
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:22:07.526926+00:00
-- url     : https://prove2.me/submissions/8ba98d12-2ee6-4bb0-98a1-6823722f63f2

import Mathlib
import Definitions.hex_4e.hex_2c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_SectionInputs
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_2f.hex_6d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_ExistsUniqueStatement
import Definitions.hex_a9.hex_83.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsEmbeddingPieces
import Definitions.hex_30.hex_54.Def_Development_WeilBound_CoreStatements_RationalSupMetrics_MhbNeg
import Definitions.hex_38.hex_5b.Def_Development_WeilBound_CoreStatements_RationalSupMetrics_ExistsFieldHomOnOpen
import Theorems.hex_5f.hex_27.Thm_MultiProjectiveCoordinates_Val_V_hasVal
import Theorems.hex_82.hex_92.Thm_MultiProjectiveCoordinates_Val_exists_hom
import Theorems.hex_d8.hex_ec.Thm_MultiProjectiveCoordinates_Val_exists_prim
import Theorems.hex_d1.hex_0b.Thm_MultiProjectiveCoordinates_Val_mem_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.Small Filter Topology
namespace MultiProjectiveCoordinates
theorem _root_.solution : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω] (y : (Σ k, ι k) → Ω) (F : Type) [Field F] [NumberField F] [Algebra F Ω], Birational y → IsRelevant (mCoordIdeal y) → ∃ h : MRing ι, IsFormOff (mCoordIdeal y) h ∧ ∀ (𝕜 : Type) [Field 𝕜] [CharZero 𝕜] (z : (Σ k, ι k) → 𝕜), z ∈ ptsOver 𝕜 (mCoordIdeal y) → aeval z h ≠ 0 → ∃ φ : F →+* 𝕜, ∀ θ : F, HasVal y 0 (algebraMap F Ω θ) z (φ θ) := by
  intro K _ ι _ Ω _ y F _ _ _ hbir _
  obtain ⟨ω, -, hω⟩ := MultiProjectiveCoordinates.Val.exists_prim F
  obtain ⟨d, g, h, hg, hh, n, e⟩ := hbir (algebraMap F Ω ω)
  refine ⟨h, ⟨⟨d, hh⟩, fun hm => n ((MultiProjectiveCoordinates.Val.mem_iff y hh).1 hm)⟩, ?_⟩
  intro 𝕜 _ _ z hz hn
  have hx : MultiProjectiveCoordinates.Val.V y z (algebraMap F Ω ω) (aeval z g / aeval z h) :=
    ⟨d, g, h, hg, hh, e, hn, by rw [div_mul_cancel₀ _ hn]⟩
  obtain ⟨φ, hφ⟩ := MultiProjectiveCoordinates.Val.exists_hom hz.2 hω hx
  exact ⟨φ, fun θ => (hφ θ).hasVal⟩
end MultiProjectiveCoordinates
