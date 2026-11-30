-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.bessel_map_transport_pi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:14:20.496803+00:00
-- url     : https://prove2.me/submissions/307e7e54-2cee-4492-8330-d5e072a196cb

import Definitions.hex_de.hex_94.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_ExistsTowerOfLocalSetting
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_51.hex_06.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_OrderedAtRanksOfPositionChange

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ContDiff
open Formalism.MainNotions.S Formalism.MainNotions.CayleySignature Formalism.BasicNotions
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {H H' : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup H']
  [InnerProductSpace ℂ H']
namespace Formalism.MainNotions.LeviCoordinates
theorem _root_.solution (σ : CayleySignature.Mat k r → (H →L[ℂ] H)) {Vp Vp' : Type} [NormedAddCommGroup Vp] [InnerProductSpace ℂ Vp]
    [NormedAddCommGroup Vp'] [InnerProductSpace ℂ Vp'] (z : Fin (2 * r + k + 1) → ℂ) (ψ : CayleySignature.Mat k r → ℂ)
    (π : CayleySignature.Mat k r → (Vp →L[ℂ] Vp)) (π' : CayleySignature.Mat k r → (Vp' →L[ℂ] Vp')) (A : Vp ≃ₗᵢ[ℂ] Vp')
    (hA : ∀ h ∈ Formalism.QuantumDeterminants.UWset k r z, ∀ x, A (π h x) = π' h (A x)) (B : H → Vp) (N : ℕ)
    (hB : IsBesselMapSm z ψ σ π B) (hO : HasOrdLe k r N σ B) (hne : ∃ x ∈ smoothVecs (k := k) (r := r) σ, B x ≠ 0) :
    IsBesselMapSm z ψ σ π' (fun x => A (B x)) ∧ HasOrdLe k r N σ (fun x => A (B x)) ∧
      ∃ x ∈ smoothVecs (k := k) (r := r) σ, A (B x) ≠ 0 := by
  obtain ⟨b1, b2, b3, C, Ws, hWs, hbd⟩ := hB
  refine ⟨⟨fun v hv w hw => ?_, fun c v hv => ?_, fun h hh m hm v hv => ?_, C, Ws, hWs, fun v hv => ?_⟩, ?_, ?_⟩
  · show A (B (v + w)) = _
    rw [b1 v hv w hw, map_add]
  · show A (B (c • v)) = _
    rw [b2 c v hv, map_smul]
  · show A (B (σ (h * m) v)) = _
    rw [b3 h hh m hm v hv, map_smul, hA h hh]
  · show ‖A (B v)‖ ≤ _
    rw [A.norm_map]; exact hbd v hv
  · obtain ⟨C', Ws', hW', hbd'⟩ := hO
    exact ⟨C', Ws', hW', fun v hv => by
      show ‖A (B v)‖ ≤ _
      rw [A.norm_map]; exact hbd' v hv⟩
  · obtain ⟨x, hx, hxne⟩ := hne
    exact ⟨x, hx, fun h => hxne (A.injective (by rw [h, map_zero]))⟩
end Formalism.MainNotions.LeviCoordinates
