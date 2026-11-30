-- Prove2me | solution 1 for Formalism.MainNotions.S.Pv.Frames.Zhat_conjI
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:08:39.327799+00:00
-- url     : https://prove2.me/submissions/a2c74ce8-e652-4c52-a9ce-a9405b1f71ac

import Definitions.hex_5f.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_BigCellConjI
import Definitions.hex_83.hex_ba.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeadMinorK
import Definitions.hex_ca.hex_6b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_FramesPt
import Theorems.hex_f2.hex_0d.Thm_Formalism_MainNotions_S_Pv_Frames_tT_mulVec_fvec
import Theorems.hex_8d.hex_11.Thm_Formalism_MainNotions_S_Pv_Frames_herm_tTi
import Theorems.hex_e0.hex_27.Thm_Formalism_MainNotions_S_Pv_Frames_herm_smul_left
import Theorems.hex_50.hex_af.Thm_Formalism_MainNotions_S_Pv_Frames_herm_smul_right

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Pv Formalism.MainNotions.S.Pv.Frames
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB
namespace Formalism.MainNotions.S.Pv.Frames
theorem _root_.solution {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ} (hz : inWb k r z) (hz' : inWb k r z')
    (g : Mx k r) (a b : Fin (r + 1)) :
    Zhat k r z z' (tTi k r * g * tT k r) a b = Complex.I ^ b.val * star (Complex.I ^ a.val) * Zhat k r z z' g a b := by
  unfold Zhat
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, herm_tTi, tT_mulVec_fvec hz', tT_mulVec_fvec hz,
    Matrix.mulVec_smul, herm_smul_left, herm_smul_right]
  ring
end Formalism.MainNotions.S.Pv.Frames
