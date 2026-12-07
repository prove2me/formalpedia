-- Prove2me | solution 2 for Formalism.MainNotions.S.Pv.Frames.unit_normSq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:58:33.07859+00:00
-- url     : https://prove2.me/submissions/e8b47ff2-facf-46d1-96c3-a020d35e7032

import Definitions.hex_5f.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_BigCellConjI
import Definitions.hex_83.hex_ba.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeadMinorK
import Definitions.hex_ca.hex_6b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_FramesPt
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
theorem solution (r e : ℕ) : Complex.normSq ((-1 : ℂ) ^ r * (-Complex.I) ^ e) = 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
