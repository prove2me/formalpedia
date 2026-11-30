-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.deriv_clm_comp_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:19:50.549533+00:00
-- url     : https://prove2.me/submissions/cfe12bcb-c121-45da-8574-21890de6ecec

import Definitions.hex_51.hex_06.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_OrderedAtRanksOfPositionChange
import Definitions.hex_9b.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_OrderedAtRanksOfPositionElement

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
namespace Formalism.MainNotions.LeviCoordinates
theorem _root_.solution {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (L L' : H →L[ℂ] H)
    (hL : ∀ y, L' (L y) = y) (f : ℝ → H) : deriv (fun t => L (f t)) 0 = L (deriv f 0) := by
  by_cases hd : DifferentiableAt ℝ f 0
  · exact ((L.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hd.hasDerivAt).deriv
  · have hd' : ¬ DifferentiableAt ℝ (fun t => L (f t)) 0 := fun h => hd (by
      have h2 := (L'.restrictScalars ℝ).differentiableAt.comp (0 : ℝ) h
      have e : ((L'.restrictScalars ℝ : H →L[ℝ] H) : H → H) ∘ (fun t => L (f t)) = f := by
        funext t; exact hL (f t)
      rwa [e] at h2)
    rw [deriv_zero_of_not_differentiableAt hd, deriv_zero_of_not_differentiableAt hd', map_zero]
end Formalism.MainNotions.LeviCoordinates
