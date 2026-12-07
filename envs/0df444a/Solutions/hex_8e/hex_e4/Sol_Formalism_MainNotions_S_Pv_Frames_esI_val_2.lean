-- Prove2me | solution 2 for Formalism.MainNotions.S.Pv.Frames.esI_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:55:49.756372+00:00
-- url     : https://prove2.me/submissions/86158516-6403-46f5-8724-8353faebfcdd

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
theorem solution {k r : ℕ} (a : Fin r) : (esI k r a).val = 2 * r + k - a.val := by 
  rfl
