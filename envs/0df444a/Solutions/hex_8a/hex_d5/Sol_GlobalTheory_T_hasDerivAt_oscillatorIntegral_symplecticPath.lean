-- Prove2me | solution 1 for GlobalTheory.T.hasDerivAt_oscillatorIntegral_symplecticPath
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T04:51:03.826421+00:00
-- url     : https://prove2.me/submissions/c06fcc8d-36e8-4cde-9296-fada56a58561

import Mathlib
import Definitions.hex_00.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasDerivAtOscillatorIntegralSymplecticPath
import Definitions.hex_47.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsQuadOfPlane
import Definitions.hex_89.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOscillatorActionUnitaryGroupHermitian
import Definitions.hex_37.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergSmoothOfWeakDerivativeClosedSet
import Definitions.hex_0a.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_PolarConjTranspose
import Definitions.hex_ac.hex_16.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CommuteGelfandInvariantMatrixUnitsOfGlRel
import Definitions.hex_ec.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasDerivAtOscillatorIntegralSymplecticPathStatement
import Theorems.hex_ca.hex_4c.Thm_GlobalTheory_Mem_Lift_OscDeriv_hasDerivAt_osc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Complex Matrix GlobalTheory.RealWeil GlobalTheory.Mem.Lift
open scoped RealInnerProductSpace ContDiff Real ComplexOrder Topology
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (B : Type) [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B] (J : V ≃ₗᵢ[ℝ] V) (ρ : V → B →L[ℂ] B), (∀ x, J (J x) = -x) → ∀ h : IsHeis (omJ J) ρ, ∀ (a : ℝ → V →L[ℝ] V) (X : V →L[ℝ] V), a 0 = 1 → HasDerivAt a X 0 → (∀ t x y, omJ J (a t x) (a t y) = omJ J x y) → ∀ (κ : Type) [Fintype κ] (c : κ → ℂ) (p q : κ → V), IsQuadOf (omJ J) X c p q → ∃ lam : ℂ, ∀ f, Sm ρ f → HasDerivAt (fun t : ℝ => ∫ w, ρ (a t w) (∫ u, gau u • ρ (a t u) (proj h (ρ (-w) f)))) (quad ρ c p q f + lam • f) 0 := by
  first | exact @GlobalTheory.Mem.Lift.OscDeriv.hasDerivAt_osc | exact GlobalTheory.Mem.Lift.OscDeriv.hasDerivAt_osc | (intros; apply GlobalTheory.Mem.Lift.OscDeriv.hasDerivAt_osc <;> assumption)
end _root_.GlobalTheory.T
