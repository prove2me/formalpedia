-- Prove2me | solution 1 for GroundTheory.Automorphic.CompactAbelianFourier.hasSum_norm_sq_fourier
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:36:02.038634+00:00
-- url     : https://prove2.me/submissions/f4832113-997d-47d8-a8ee-5853637f7f80

import Mathlib
import Definitions.hex_6b.hex_e2.Def_GroundTheory_AutomorphicForms_CompactSelfAdjoint
import Definitions.hex_c3.hex_0f.Def_GroundTheory_AutomorphicForms_HilbertSchmidtCompact
import Definitions.hex_df.hex_18.Def_GroundTheory_AutomorphicForms_HilbertSchmidtKernel
import Definitions.hex_e9.hex_e7.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsCharNeOne
import Definitions.hex_73.hex_5e.Def_GroundTheory_AutomorphicForms_CompactAbelianCharacters
import Theorems.hex_7f.hex_e3.Thm_GroundTheory_Automorphic_CompactAbelianFourier_coe_charBasis

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open MeasureTheory Filter Topology Module End
open scoped InnerProductSpace ComplexConjugate ENNReal
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.CompactAbelianFourier
noncomputable section
set_option linter.unusedSectionVars false
variable {C : Type*} [CommGroup C] [TopologicalSpace C] [IsTopologicalGroup C] [CompactSpace C]
  [T2Space C]
variable [MeasurableSpace C] [BorelSpace C] (μ : Measure C) [μ.IsHaarMeasure]
variable [IsProbabilityMeasure μ]
namespace GroundTheory.Automorphic.CompactAbelianFourier
theorem _root_.solution (f : Lp ℂ 2 μ) :
    HasSum (fun χ : C →ₜ* Circle => ‖⟪charL2 μ χ, f⟫_ℂ‖ ^ 2) (‖f‖ ^ 2) := by
  have h := (charBasis μ).hasSum_inner_mul_inner f f
  rw [inner_self_eq_norm_sq_to_K] at h
  simp only [coe_charBasis] at h
  have e : ∀ χ, ⟪f, charL2 μ χ⟫_ℂ * ⟪charL2 μ χ, f⟫_ℂ = ((‖⟪charL2 μ χ, f⟫_ℂ‖ ^ 2 : ℝ) : ℂ) :=
    fun χ => by rw [← inner_conj_symm, Complex.conj_mul']; push_cast; ring
  have h2 : HasSum (fun χ => ((‖⟪charL2 μ χ, f⟫_ℂ‖ ^ 2 : ℝ) : ℂ)) ((‖f‖ ^ 2 : ℝ) : ℂ) := by
    simp only [e] at h
    rw [Complex.ofReal_pow]
    exact h
  exact Complex.hasSum_ofReal.1 h2
end GroundTheory.Automorphic.CompactAbelianFourier
