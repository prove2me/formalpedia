-- Prove2me | solution 1 for Formalism.MainNotions.BridgeCPX.cpTheta_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:33:32.398137+00:00
-- url     : https://prove2.me/submissions/c36759de-ad1d-4915-bf70-bc8c452d54ef

import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_ba.hex_87.Def_Formalism_RealPlaceAnalysis_SmoothOnGVIff
import Definitions.hex_87.hex_64.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CartanInvolutionConjTransposeMul
import Definitions.hex_7b.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_RightDerivativeZeroOutsideSupport
import Definitions.hex_40.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_DecayHypothesisOfLargeConstants
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_5e.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleySignature
import Definitions.hex_df.hex_7d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCPX

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology
open scoped InnerProductSpace ContDiff Convolution
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeCPX
open Formalism.MainNotions.S Formalism.REAL
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [T2Space K] [MeasurableSpace K]
  [BorelSpace K] (μ : Measure K) [μ.IsHaarMeasure] {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] (ρ : K → H →L[ℂ] H)
variable {ρ}
namespace Formalism.MainNotions.BridgeCPX
theorem _root_.solution (hm : ∀ a b, ρ (a * b) = (ρ a).comp (ρ b)) (hi : ∀ a v, ‖ρ a v‖ = ‖v‖)
    (hc : ∀ v, Continuous fun a => ρ a v) (S : Submodule ℂ H) (x v : H) (y : S) :
    cpTheta μ hc S x v y ∈ eqImg ρ S := by
  have : LinearMap.range (cpTheta μ hc S x v) ≤ eqImg ρ S := by
    apply le_sSup
    refine ⟨cpTheta μ hc S x v, ?_, rfl⟩
    intro g y w hw
    show ∫ a, ⟪ρ a x, (w : H)⟫_ℂ • ρ a v ∂μ = ρ g (∫ a, ⟪ρ a x, (y : H)⟫_ℂ • ρ a v ∂μ)
    rw [← ContinuousLinearMap.integral_comp_comm _ (integrable_coefficient_smul μ hc x v y)]
    rw [← integral_mul_left_eq_self (fun a => ⟪ρ a x, (w : H)⟫_ℂ • ρ a v) g]
    congr 1; funext a
    rw [map_smul, hw, hm g a]
    congr 1
    show ⟪ρ g (ρ a x), ρ g y⟫_ℂ = _
    let L : H →ₗᵢ[ℂ] H := ⟨(ρ g : H →ₗ[ℂ] H), fun x => hi _ x⟩
    exact L.inner_map_map _ _
  exact this ⟨y, rfl⟩
end Formalism.MainNotions.BridgeCPX
