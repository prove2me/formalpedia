-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.smooth_vectors_translate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T13:00:22.655452+00:00
-- url     : https://prove2.me/submissions/2ae60b6b-9203-4d6b-b4e0-453eb8c91cca

import Definitions.hex_51.hex_06.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_OrderedAtRanksOfPositionChange
import Definitions.hex_9b.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_OrderedAtRanksOfPositionElement
import Theorems.hex_48.hex_ea.Thm_Formalism_MainNotions_LeviCoordinates_mat_mul_mem_UH_Hpk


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
variable {k r : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (σ : CayleySignature.Mat k r → (H →L[ℂ] H))
  (hmul : ∀ x ∈ Formalism.QuantumDeterminants.UH (Formalism.QuantumDeterminants.Hpk k r), ∀ y ∈ Formalism.QuantumDeterminants.UH (Formalism.QuantumDeterminants.Hpk k r), σ (x * y) = (σ x).comp (σ y))
  (hone : σ 1 = 1)
include hmul
namespace Formalism.MainNotions.LeviCoordinates
theorem _root_.solution {ai : CayleySignature.Mat k r} (hai : ai ∈ Formalism.QuantumDeterminants.UH (Formalism.QuantumDeterminants.Hpk k r)) {v : H}
    (hv : v ∈ smoothVecs (k := k) (r := r) σ) : σ ai v ∈ smoothVecs (k := k) (r := r) σ := by
  intro g₀ hg₀
  obtain ⟨Uo, F, hO, hmem, hF, hEq⟩ := hv (g₀ * ai) (mat_mul_mem_UH_Hpk hg₀ hai)
  let L : CayleySignature.Mat k r →L[ℝ] CayleySignature.Mat k r := LinearMap.toContinuousLinearMap (LinearMap.mulRight ℝ ai)
  have hL : ∀ g, L g = g * ai := fun g => rfl
  refine ⟨L ⁻¹' Uo, fun g => F (L g), hO.preimage L.continuous, hmem, ?_, fun g hg hin => ?_⟩
  · exact hF.comp L.contDiff.contDiffOn (fun g hg => hg)
  · have h1 : σ (g * ai) v = F (g * ai) := hEq (g * ai) hg (mat_mul_mem_UH_Hpk hin hai)
    show σ g (σ ai v) = F (L g)
    rw [hL, ← h1, hmul g hin ai hai]; rfl
end Formalism.MainNotions.LeviCoordinates
