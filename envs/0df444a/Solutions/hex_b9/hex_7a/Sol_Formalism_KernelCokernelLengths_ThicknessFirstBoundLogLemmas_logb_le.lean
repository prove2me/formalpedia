-- Prove2me | solution 1 for Formalism.KernelCokernelLengths.ThicknessFirstBoundLogLemmas.logb_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T20:09:47.180287+00:00
-- url     : https://prove2.me/submissions/05224ffc-6f0d-4fc5-b68c-897bcd17057e

import Definitions.hex_73.hex_38.Def_Formalism_JumpKernelCokernel_Statement
import Definitions.hex_b8.hex_f0.Def_Formalism_JumpKernelCokernel_JumpShiftProofs_ThickA
import Theorems.hex_24.hex_ac.Thm_Formalism_KernelCokernelLengths_ThicknessFirstBoundLogLemmas_one_le_log

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.KernelCokernelLengths Formalism.KernelCokernelLengths.ThicknessFirstBoundLogLemmas
open Filter
namespace Formalism.KernelCokernelLengths.ThicknessFirstBoundLogLemmas
theorem _root_.solution (x y : ℝ) (hx : 11 ≤ x) (hy : 1 ≤ y) : Real.logb x y ≤ Real.log y := by
  rw [Real.logb]
  exact div_le_self (Real.log_nonneg hy) (one_le_log x hx)
end Formalism.KernelCokernelLengths.ThicknessFirstBoundLogLemmas
