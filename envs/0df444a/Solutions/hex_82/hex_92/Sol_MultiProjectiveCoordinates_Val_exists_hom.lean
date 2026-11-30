-- Prove2me | solution 1 for MultiProjectiveCoordinates.Val.exists_hom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:10:40.824829+00:00
-- url     : https://prove2.me/submissions/98560826-dff4-4a09-b7c7-cb7dc7ae3b73

import Mathlib
import Definitions.hex_4e.hex_2c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_SectionInputs
import Definitions.hex_60.hex_8b.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PConeTrdeg
import Definitions.hex_d3.hex_e3.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_IsMultiHomogIdealIff
import Definitions.hex_30.hex_54.Def_Development_WeilBound_CoreStatements_RationalSupMetrics_MhbNeg
import Theorems.hex_c4.hex_55.Thm_MultiProjectiveCoordinates_Val_V_uniq
import Theorems.hex_f0.hex_53.Thm_MultiProjectiveCoordinates_Val_V_add
import Theorems.hex_d4.hex_86.Thm_MultiProjectiveCoordinates_Val_V_mul
import Theorems.hex_db.hex_15.Thm_MultiProjectiveCoordinates_Val_V_int
import Theorems.hex_95.hex_83.Thm_MultiProjectiveCoordinates_Val_V_rat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MultiProjectiveCoordinates MultiProjectiveCoordinates.Val
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights GlobalTheory.CompanionTheory.Ar.Small
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
variable {𝕜 : Type} [Field 𝕜]
variable {y : (Σ k, ι k) → Ω} {z : (Σ k, ι k) → 𝕜}
namespace MultiProjectiveCoordinates.Val
theorem _root_.solution [CharZero 𝕜] {F : Type} [Field F] [NumberField F] [Algebra F Ω]
    (hz : ∀ f ∈ mCoordIdeal y, aeval z f = 0) {ω : F} (hω : Algebra.adjoin ℚ {ω} = ⊤) {x : 𝕜}
    (hx : V y z (algebraMap F Ω ω) x) : ∃ φ : F →+* 𝕜, ∀ θ : F, V y z (algebraMap F Ω θ) (φ θ) := by
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap F Ω).injective
  have hall : ∀ θ : F, ∃ w, V y z (algebraMap F Ω θ) w := by
    intro θ
    have hθ : θ ∈ Algebra.adjoin ℚ {ω} := hω ▸ Algebra.mem_top
    induction hθ using Algebra.adjoin_induction with
    | mem a ha => exact ⟨x, by rw [Set.mem_singleton_iff.1 ha]; exact hx⟩
    | algebraMap q => exact ⟨q, by simpa using V.rat q⟩
    | add a b _ _ ha hb =>
      obtain ⟨u, hu⟩ := ha
      obtain ⟨v, hv⟩ := hb
      exact ⟨_, by rw [map_add]; exact hu.add hv⟩
    | mul a b _ _ ha hb =>
      obtain ⟨u, hu⟩ := ha
      obtain ⟨v, hv⟩ := hb
      exact ⟨_, by rw [map_mul]; exact hu.mul hv⟩
  choose φ hφ using hall
  refine ⟨⟨⟨⟨φ, ?_⟩, ?_⟩, ?_, ?_⟩, hφ⟩
  · exact (hφ 1).uniq hz (by simpa using V.int (y := y) (z := z) 1)
  · intro a b
    exact (hφ _).uniq hz (by rw [map_mul]; exact (hφ a).mul (hφ b))
  · exact (hφ 0).uniq hz (by simpa using V.int (y := y) (z := z) 0)
  · intro a b
    exact (hφ _).uniq hz (by rw [map_add]; exact (hφ a).add (hφ b))
end MultiProjectiveCoordinates.Val
