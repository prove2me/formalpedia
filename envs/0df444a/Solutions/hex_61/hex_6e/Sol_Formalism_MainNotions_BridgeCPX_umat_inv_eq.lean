-- Prove2me | solution 1 for Formalism.MainNotions.BridgeCPX.umat_inv_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T12:20:29.881046+00:00
-- url     : https://prove2.me/submissions/d610dee0-d740-475c-8ca8-7c38c3f3120c

import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_ba.hex_87.Def_Formalism_RealPlaceAnalysis_SmoothOnGVIff
import Definitions.hex_87.hex_64.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CartanInvolutionConjTransposeMul
import Definitions.hex_7b.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_RightDerivativeZeroOutsideSupport
import Definitions.hex_40.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_DecayHypothesisOfLargeConstants
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_5e.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleySignature
import Definitions.hex_df.hex_7d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCPX
import Theorems.hex_40.hex_6e.Thm_Formalism_REAL_indefinite_unitary_inv_closed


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
variable {n : ℕ} {ε : Fin n → Bool} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
namespace Formalism.MainNotions.BridgeCPX
theorem _root_.solution (a : UJ ε) : umat a⁻¹ = sharpL ε (umat a) := by
  have h3 : umat a⁻¹ * umat a = 1 := by
    show umat (a⁻¹ * a) = 1
    rw [inv_mul_cancel]; rfl
  have h4 := (indefinite_unitary_inv_closed n ε (umat a) (umat_mem a)).1
  calc umat a⁻¹ = umat a⁻¹ * (umat a * (Jm ε * (umat a)ᴴ * Jm ε)) := by rw [h4, Matrix.mul_one]
    _ = Jm ε * (umat a)ᴴ * Jm ε := by rw [← Matrix.mul_assoc, h3, Matrix.one_mul]
end Formalism.MainNotions.BridgeCPX
