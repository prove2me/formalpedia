-- Prove2me | solution 1 for Formalism.KernelCokernelLengths.ThicknessSecondBoundLogLemmas.coef_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T20:12:20.06087+00:00
-- url     : https://prove2.me/submissions/1efa8326-111e-40d1-a6d5-a6a412a26c8c

import Definitions.hex_73.hex_38.Def_Formalism_JumpKernelCokernel_Statement
import Definitions.hex_c3.hex_06.Def_Formalism_JumpKernelCokernel_JumpShiftProofs_ThickB

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.KernelCokernelLengths Formalism.KernelCokernelLengths.ThicknessSecondBoundLogLemmas
namespace Formalism.KernelCokernelLengths.ThicknessSecondBoundLogLemmas
theorem _root_.solution (ℓ : ℕ) (hℓ : 11 ≤ ℓ) :
    (2 * (ℓ : ℝ) - 1) / ((ℓ : ℝ) - 1) ^ 2 ≤ 21 / 100 := by
  have h : (11 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hpos : 0 < ((ℓ : ℝ) - 1) ^ 2 := by nlinarith
  rw [div_le_div_iff₀ hpos (by norm_num)]
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (by linarith : (0 : ℝ) ≤ 21 * ℓ - 11)]
end Formalism.KernelCokernelLengths.ThicknessSecondBoundLogLemmas
