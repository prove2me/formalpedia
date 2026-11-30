-- Prove2me | solution 1 for Formalism.MainNotions.FrameBoundFromBesselTorus.ptMat_ptTr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:18:43.999518+00:00
-- url     : https://prove2.me/submissions/f6cf0551-023a-4b7f-8852-96a1e2ab9dec

import Definitions.hex_62.hex_12.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StarVecMulDM
import Definitions.hex_e6.hex_e1.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RatioInvLeFrameFactor
import Theorems.hex_36.hex_55.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_ptEntry_scaleBlocks

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FrameBoundFromBesselTorus
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.OnePlaceEstimates
variable {k r : ℕ} {κ τ : ℝ}
namespace Formalism.MainNotions.FrameBoundFromBesselTorus
theorem _root_.solution (hκ : 0 < κ) (hτ : 0 < τ) (γ : Point ℂ (r + 1)) (a b : Fin (r + 1)) :
    ptMat (ptTr κ τ hκ hτ γ) a b = ((tF r κ τ a * tF r κ τ b : ℝ) : ℂ) * ptMat γ a b := by
  have := ptEntry_scaleBlocks (κ := κ) (τ := τ) (r := r) 0 γ.1 a.val b.val (by rw [γ.2.2]; omega)
  rw [zero_add, zero_add] at this
  exact this
end Formalism.MainNotions.FrameBoundFromBesselTorus
