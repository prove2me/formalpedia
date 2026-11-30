-- Prove2me | solution 1 for UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.KX.fix_swap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T00:30:52.98861+00:00
-- url     : https://prove2.me/submissions/c126d0c8-fa00-4cc5-9abd-d2695661399a

import Mathlib
import Definitions.hex_1c.hex_00.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_SpectralOperatorNorms_HeightTwoBlocks_ZeroLine

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.KX
namespace UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.KX
theorem _root_.solution {G Y : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y] (ν : Measure G) [IsFiniteMeasure ν]
    (U : Set G) (hU : IsCompact U) (hν : ∀ᵐ k ∂ν, k ∈ U) (e : G → ℂ) (he : Continuous e) (ρ : Measure Y) [IsFiniteMeasure ρ]
    (H : G × Y → ℂ) (hH : Continuous H) (hb : ∀ C : Set G, IsCompact C → ∃ B : ℝ, ∀ᵐ y ∂ρ, ∀ x ∈ C, ‖H (x, y)‖ ≤ B)
    (g : G) (hf : ∀ y, ∫ k, e k * H (g * k, y) ∂ν = H (g, y)) :
    ∫ k, e k * ∫ y, H (g * k, y) ∂ρ ∂ν = ∫ y, H (g, y) ∂ρ := by
  obtain ⟨B, hB⟩ := hb _ (hU.image (continuous_const_mul g))
  obtain ⟨D, hD⟩ := hU.exists_bound_of_continuousOn he.continuousOn
  have hi : Integrable (Function.uncurry fun k y => e k * H (g * k, y)) (ν.prod ρ) := by
    refine Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) (D * B) ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hν, Measure.quasiMeasurePreserving_snd.ae hB] with z h1 h2
    simp only [Function.uncurry, norm_mul]
    exact mul_le_mul (hD _ h1) (h2 _ ⟨_, h1, rfl⟩) (norm_nonneg _) ((norm_nonneg _).trans (hD _ h1))
  simp only [← integral_const_mul]
  rw [integral_integral_swap hi]
  simp only [hf]
end UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.KX
