-- Prove2me | solution 1 for P2M_ChowFormHeightComparison__GenericDenseBound_generic_dense_ee964dcb260b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T17:15:22.395209+00:00
-- url     : https://prove2.me/submissions/2c7eac46-08fa-4f2a-8189-75f27962ca71

import Mathlib
import Definitions.hex_0d.hex_16.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PRatPrimeDense
import Definitions.hex_4e.hex_46.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PFiniteSeparatingModel
import Definitions.hex_1d.hex_c4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PRootsNear
import Definitions.hex_56.hex_55.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PRootsBounded
import Definitions.hex_7f.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPolyNonvanishDense
import Definitions.hex_e0.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PNoetherProjection
import Definitions.hex_05.hex_95.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PRootsLiftToZeros
import Definitions.hex_6d.hex_21.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_ContinuousAeval
import Theorems.hex_e3.hex_87.Thm_P2M_ChowFormHeightComparison__GenericDenseBound_ratPrimeDense_062dbeb7107c
import Theorems.hex_30.hex_03.Thm_P2M_ChowFormHeightComparison__GenericDenseBound_continuous_aeval_4812336a3fa9
import Theorems.hex_05.hex_3d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_RatPrimeDense_continuous_aeval_9170a0851d8e
import Theorems.hex_44.hex_09.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_RootsBounded_continuous_aeval_e3fd01398676


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Filter Topology NumberField
open ChowFormHeightComparison₂ ChowFormHeightComparison₂.GenericDenseBound
namespace ChowFormHeightComparison₂.GenericDenseBound
theorem _root_.solution {n : ℕ} (P : Ideal (MvPolynomial (Fin n) ℚ)) (hP : P.IsPrime) {z₀ : Fin n → ℂ}
    (hz₀ : ∀ g ∈ P, aeval z₀ g = 0) :
    ∃ z : ℕ → Fin n → ℂ, (∀ m g, aeval (z m) g = 0 ↔ g ∈ P) ∧ Tendsto z atTop (𝓝 z₀) := by
  let V : Set (Fin n → ℂ) := {z | ∀ g ∈ P, aeval z g = 0}
  have hV : IsClosed V := by
    have : V = ⋂ g ∈ P, {z | aeval z g = 0} := by ext z; simp [V]
    rw [this]
    exact isClosed_biInter fun g _ => isClosed_eq (continuous_aeval g) continuous_const
  haveI : CompleteSpace V := hV.completeSpace_coe
  haveI : Countable (MvPolynomial (Fin n) ℚ) := (basisMonomials (Fin n) ℚ).repr.injective.countable
  let O : {f : MvPolynomial (Fin n) ℚ // f ∉ P} → Set V := fun f => {z | aeval z.1 f.1 ≠ 0}
  have hO : ∀ f, IsOpen (O f) := fun f =>
    isOpen_ne_fun ((continuous_aeval f.1).comp continuous_subtype_val) continuous_const
  have hD : ∀ f, Dense (O f) := fun f => by
    rw [Subtype.dense_iff]
    refine (ratPrimeDense (Fin n) P f.1 hP f.2).trans (closure_mono ?_)
    rintro z ⟨h1, h2⟩
    exact ⟨⟨z, h1⟩, h2, rfl⟩
  obtain ⟨u, hu, hl⟩ := mem_closure_iff_seq_limit.1 (dense_iInter_of_isOpen hO hD ⟨z₀, hz₀⟩)
  refine ⟨fun m => (u m).1, fun m g => ⟨fun h => ?_, fun h => (u m).2 g h⟩,
    (continuous_subtype_val.tendsto _).comp hl⟩
  by_contra hg
  exact Set.mem_iInter.1 (hu m) ⟨g, hg⟩ h
end ChowFormHeightComparison₂.GenericDenseBound
