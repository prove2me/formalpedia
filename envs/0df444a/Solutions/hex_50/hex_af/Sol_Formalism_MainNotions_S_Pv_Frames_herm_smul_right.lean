-- Prove2me | solution 1 for Formalism.MainNotions.S.Pv.Frames.herm_smul_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T11:24:48.748442+00:00
-- url     : https://prove2.me/submissions/1e9611e2-154d-486e-831f-152f15155fd3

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
theorem _root_.solution {m : ℕ} (H : Matrix (Fin m) (Fin m) ℂ) (c : ℂ) (v w : Fin m → ℂ) :
    herm H v (c • w) = star c * herm H v w := by
  unfold herm
  rw [star_smul, smul_dotProduct, smul_eq_mul]
end Formalism.MainNotions.S.Pv.Frames
