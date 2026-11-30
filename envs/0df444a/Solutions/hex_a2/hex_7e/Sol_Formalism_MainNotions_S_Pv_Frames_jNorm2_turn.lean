-- Prove2me | solution 1 for Formalism.MainNotions.S.Pv.Frames.jNorm2_turn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T09:00:52.898187+00:00
-- url     : https://prove2.me/submissions/2e8328b0-f3c0-4313-b69d-9ea02b3afe0f

import Definitions.hex_fc.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_FramesMeas
import Definitions.hex_ca.hex_6b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_FramesPt
import Definitions.hex_e6.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_FramesTurn
import Theorems.hex_dc.hex_11.Thm_Formalism_MainNotions_S_Pv_Frames_J_turn
import Theorems.hex_20.hex_0c.Thm_Formalism_MainNotions_S_Pv_Frames_bigCell_dT
import Theorems.hex_8e.hex_d2.Thm_Formalism_MainNotions_S_Pv_Frames_conj_eq_self


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Pv Formalism.MainNotions.S.Pv.Frames
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.MainNotions.FrameBoundFromBesselTorus
variable {k r : ℕ}
namespace Formalism.MainNotions.S.Pv.Frames
theorem _root_.solution (L : LocBessel k r) (ka : ℝ) (hc : L.c = ((2 * ka : ℝ) : ℂ)) (f : Mx k r → (L.Wq →L[ℂ] L.Wp))
    (μsec : ℂ → Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) : jNorm2 (turnL L ka) (turnF L ka f) μsec = jNorm2 L f μsec := by
  unfold jNorm2
  congr 1
  funext p
  rw [J_turn L ka hc, conj_eq_self (bigCell_dT _ _)]
end Formalism.MainNotions.S.Pv.Frames
