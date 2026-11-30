-- Prove2me | solution 1 for Formalism.MainNotions.FrameBoundFromBesselTorus.star_vecMul_dM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:10:21.620213+00:00
-- url     : https://prove2.me/submissions/88332c66-d418-4720-949d-24b30e567ebc

import Definitions.hex_be.hex_56.Def_Formalism_SharpRestriction_CuspSpanNormBounds_TrD
import Definitions.hex_62.hex_12.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StarVecMulDM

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
set_option linter.unusedVariables false
open Formalism Formalism.MainNotions Formalism.MainNotions.FrameBoundFromBesselTorus
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.OnePlaceEstimates
variable {k r : ℕ} {κ τ : ℝ}
namespace Formalism.MainNotions.FrameBoundFromBesselTorus
theorem _root_.solution (v : Fin (2 * r + k + 1) → ℂ) : star v ᵥ* dM k r κ τ = star (dM k r κ τ *ᵥ v) := by
  funext j
  rw [dM, Matrix.vecMul_diagonal, Pi.star_apply, Pi.star_apply, Matrix.mulVec_diagonal, star_mul',
    Complex.star_def, Complex.conj_ofReal, mul_comm]
end Formalism.MainNotions.FrameBoundFromBesselTorus
