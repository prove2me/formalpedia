-- Prove2me | solution 1 for Formalism.KernelCokernelLengths.CoefficientHeightLimitLemmas.hCoef_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T20:09:43.19843+00:00
-- url     : https://prove2.me/submissions/3390bdd3-4a37-44b2-b6f3-5e0e695a2476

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
theorem _root_.solution (x : ℝ) (hx : 1 < x) : Formalism.KernelCokernelLengths.hCoef x = P (1 / (x - 1)) := by
  have h1 : x - 1 ≠ 0 := by linarith
  have h0 : x ≠ 0 := by linarith
  unfold Formalism.KernelCokernelLengths.hCoef P
  field_simp
  ring
end Formalism.KernelCokernelLengths.CoefficientHeightLimitLemmas
