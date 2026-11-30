-- Prove2me | solution 1 for Formalism.MainNotions.S.Pv.Frames.GPoint_turnPt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:56:45.041115+00:00
-- url     : https://prove2.me/submissions/11689bc4-959a-4d1f-b273-1d4882f30da8

import Definitions.hex_5f.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_BigCellConjI
import Definitions.hex_83.hex_ba.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeadMinorK
import Definitions.hex_ca.hex_6b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_FramesPt
import Theorems.hex_ff.hex_f5.Thm_Formalism_MainNotions_S_Pv_Frames_leadMinor_turnPt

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
theorem _root_.solution {r : ℕ} (T T' : ℝ) (p : Point ℂ (r + 1)) : Gpt T T' (turnPt p) = Gpt T T' p := by
  unfold Gpt
  rw [leadMinor_turnPt, leadMinor_turnPt]
end Formalism.MainNotions.S.Pv.Frames
