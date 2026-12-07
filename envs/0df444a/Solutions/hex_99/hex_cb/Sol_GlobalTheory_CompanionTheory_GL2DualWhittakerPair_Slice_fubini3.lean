-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GL2DualWhittakerPair.Slice.fubini3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:46:24.370943+00:00
-- url     : https://prove2.me/submissions/977cdb5e-1eeb-463f-b28b-6ff1bcbb0949

import Mathlib
import Definitions.hex_56.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Lpart
import Definitions.hex_5e.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeftPartialFourierTwistedIntegral
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData GlobalTheory.CompanionTheory.GL2DualWhittakerPair
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GL2DualWhittakerPair GlobalTheory.CompanionTheory.GL2DualWhittakerPair.Slice
namespace GlobalTheory.CompanionTheory.GL2DualWhittakerPair.Slice
theorem _root_.solution {F : Type} [MeasurableSpace F] (μ : Measure F) [SFinite μ] (J : F × F × F → ℂ)
    (hJ : Integrable J (μ.prod (μ.prod μ))) :
    ∫ b, ∫ d, ∫ a, J (a, b, d) ∂μ ∂μ ∂μ = ∫ a, ∫ b, ∫ d, J (a, b, d) ∂μ ∂μ ∂μ := by
  have h1 : ∫ a, ∫ b, ∫ d, J (a, b, d) ∂μ ∂μ ∂μ = ∫ a, ∫ t, J (a, t) ∂(μ.prod μ) ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hJ.prod_right_ae] with a ha
    exact (integral_prod (fun t => J (a, t)) ha).symm
  have h2 : ∫ a, ∫ t, J (a, t) ∂(μ.prod μ) ∂μ = ∫ t, ∫ a, J (a, t) ∂μ ∂(μ.prod μ) :=
    integral_integral_swap (f := fun a t => J (a, t)) hJ
  have h3 : ∫ t, ∫ a, J (a, t) ∂μ ∂(μ.prod μ) = ∫ b, ∫ d, ∫ a, J (a, b, d) ∂μ ∂μ ∂μ :=
    integral_prod (fun t => ∫ a, J (a, t) ∂μ) hJ.integral_prod_right
  rw [h1, h2, h3]
end GlobalTheory.CompanionTheory.GL2DualWhittakerPair.Slice
