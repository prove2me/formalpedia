-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.pj_Q_symm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:17:50.555525+00:00
-- url     : https://prove2.me/submissions/1ec6c413-1141-46c9-be2e-4dfd744da2d6

import Definitions.hex_b0.hex_11.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_PjFdegAllPos
import Definitions.hex_31.hex_c9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_SchurRelationAddSecond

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
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
variable {G : Type} [MeasurableSpace G] (μ : Measure G) {Hs : Type} [NormedAddCommGroup Hs] [InnerProductSpace ℂ Hs]
  (σ : G → (Hs →L[ℂ] Hs)) (d : ℝ)
variable {μ σ d}
namespace Formalism.MainNotions.LeviCoordinates
theorem _root_.solution {x y x' y' : Hs} (h : pj_Q μ σ d x y x' y') : pj_Q μ σ d x' y' x y := by
  have e : (fun g => ⟪y', σ g x'⟫_ℂ * star ⟪y, σ g x⟫_ℂ) =
      fun g => (starRingEnd ℂ) (⟪y, σ g x⟫_ℂ * star ⟪y', σ g x'⟫_ℂ) := by
    funext g
    rw [map_mul, ← starRingEnd_apply, ← starRingEnd_apply, Complex.conj_conj, mul_comm]
  unfold pj_Q
  rw [e]
  refine ⟨(Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp h.1, ?_⟩
  rw [integral_conj, h.2, map_div₀, map_mul, inner_conj_symm, inner_conj_symm, Complex.conj_ofReal]
end Formalism.MainNotions.LeviCoordinates
