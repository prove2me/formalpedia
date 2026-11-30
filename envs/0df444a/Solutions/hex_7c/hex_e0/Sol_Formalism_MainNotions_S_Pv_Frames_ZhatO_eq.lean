-- Prove2me | solution 1 for Formalism.MainNotions.S.Pv.Frames.ZhatO_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:45:45.60199+00:00
-- url     : https://prove2.me/submissions/5cb5e50d-9431-432d-bcbf-57bcbc5325ca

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
namespace Formalism.MainNotions.S.Pv.Frames
theorem _root_.solution {k r : ℕ} (z z' : Fin (2 * r + k + 1) → ℂ) (g : Mx k r) (a b : Fin (r + 1)) :
    Zhat k r z z' g a b = (-1 : ℂ) ^ (r - b.val) * ZhatO k r z z' g a b := by
  unfold ZhatO
  rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul]
  norm_num
end Formalism.MainNotions.S.Pv.Frames
