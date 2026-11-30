-- Prove2me | solution 1 for Formalism.KernelCokernelLengths.CoefficientHeightLimitLemmas.P_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T20:09:39.423643+00:00
-- url     : https://prove2.me/submissions/fe7261d5-f104-4abb-b315-0419081616e5

import Definitions.hex_73.hex_38.Def_Formalism_JumpKernelCokernel_Statement
import Definitions.hex_bd.hex_27.Def_Formalism_JumpKernelCokernel_JumpShiftProofs_HCoefLim

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.KernelCokernelLengths Formalism.KernelCokernelLengths.CoefficientHeightLimitLemmas
namespace Formalism.KernelCokernelLengths.CoefficientHeightLimitLemmas
theorem _root_.solution {s t : ℝ} (ht : 0 ≤ t) (hts : t ≤ s) : P t ≤ P s := by
  unfold P
  have hs : 0 ≤ s := le_trans ht hts
  nlinarith [mul_le_mul hts hts ht hs, pow_le_pow_left₀ ht hts 3, pow_le_pow_left₀ ht hts 2]
end Formalism.KernelCokernelLengths.CoefficientHeightLimitLemmas
