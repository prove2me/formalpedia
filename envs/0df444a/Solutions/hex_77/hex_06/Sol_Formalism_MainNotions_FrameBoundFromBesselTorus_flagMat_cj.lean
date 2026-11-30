-- Prove2me | solution 1 for Formalism.MainNotions.FrameBoundFromBesselTorus.flagMat_cj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:06:11.878177+00:00
-- url     : https://prove2.me/submissions/473b07f3-3822-468a-95d2-2349215ddda6

import Definitions.hex_be.hex_56.Def_Formalism_SharpRestriction_CuspSpanNormBounds_TrD
import Definitions.hex_62.hex_12.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StarVecMulDM
import Theorems.hex_fe.hex_3d.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_cj_mulVec
import Theorems.hex_b1.hex_a1.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_dM_mulVec_fvec
import Theorems.hex_ab.hex_8e.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_dMi_mulVec_apply
import Theorems.hex_1c.hex_9c.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_tV_eI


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
theorem _root_.solution (hκ : 0 < κ) (hτ : 0 < τ) {z : Fin (2 * r + k + 1) → ℂ} (hz : inWb k r z) (x : Mx k r)
    (i j : Fin (r + 1)) (hi : i.val < r) :
    flagMat k r ((τ : ℂ) • z) (cj k r κ τ x) i j =
      ((tF r κ τ j.val / tF r κ τ i.val : ℝ) : ℂ) * flagMat k r z x i j := by
  unfold flagMat
  rw [dif_pos hi, dif_pos hi, cj_mulVec, dM_mulVec_fvec hz j, Matrix.mulVec_smul, dMi_mulVec_apply, tV_eI,
    Pi.smul_apply, smul_eq_mul]
  push_cast; ring
end Formalism.MainNotions.FrameBoundFromBesselTorus
