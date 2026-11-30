-- Prove2me | solution 1 for Formalism.MainNotions.S.Pv.Frames.tTi_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T15:45:42.75419+00:00
-- url     : https://prove2.me/submissions/0a0d07b7-c5a4-48d5-bc0d-66a4413fdb8f

import Definitions.hex_2e.hex_ed.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RootMeasBig
import Definitions.hex_24.hex_52.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_FramesTor
import Theorems.hex_37.hex_69.Thm_Formalism_MainNotions_S_Pv_Frames_tT_mul_tTi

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
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S
namespace Formalism.MainNotions.S.Pv.Frames
theorem _root_.solution (k r : ℕ) : (tTi k r)⁻¹ = tT k r := by
  exact Matrix.inv_eq_left_inv (tT_mul_tTi k r)
end Formalism.MainNotions.S.Pv.Frames
