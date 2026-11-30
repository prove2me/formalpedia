-- Prove2me | solution 1 for Formalism.MainNotions.S.Pv.Frames.esI_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:40:50.592587+00:00
-- url     : https://prove2.me/submissions/a2c1b6c0-43bc-4aeb-bf51-263465e32b8f

import Definitions.hex_24.hex_52.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_FramesTor
import Definitions.hex_5f.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_BigCellConjI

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
theorem _root_.solution {k r : ℕ} (a : Fin r) : (esI k r a).val = 2 * r + k - a.val := rfl
end Formalism.MainNotions.S.Pv.Frames
