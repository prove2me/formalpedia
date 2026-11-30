-- Prove2me | solution 1 for P2M_Formalism_KernelCokernelLengths_ThicknessSecondBoundLogLemmas_logb_nonneg__209f4304a993
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T23:01:41.649951+00:00
-- url     : https://prove2.me/submissions/b1f0c7a3-e714-4a05-837b-8c5c867efa87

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
theorem _root_.solution (ℓ : ℕ) (hℓ : 11 ≤ ℓ) (x : ℝ) (hx : 1 ≤ x) :
    0 ≤ Real.logb (ℓ : ℝ) x := by
  have h : (1 : ℝ) < ℓ := by
    have : (11 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
    linarith
  exact Real.logb_nonneg h hx
end Formalism.KernelCokernelLengths.ThicknessSecondBoundLogLemmas
