-- Prove2me | solution 1 for Formalism.KernelCokernelLengths.cokernelLengthLeOfSurjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T00:42:51.148468+00:00
-- url     : https://prove2.me/submissions/16f48ce2-0289-45ec-a587-f44ea5736a04

import Definitions.hex_36.hex_ed.Def_Formalism_JumpKernelCokernel_KerCokerEq
import Definitions.hex_c0.hex_63.Def_Formalism_JumpKernelCokernel_JumpShiftProofs_KerCokerEq
import Theorems.hex_a1.hex_3d.Thm_Formalism_KernelCokernelLengths_KernelCokernelEqualityLemmas_coker

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace Formalism.KernelCokernelLengths
theorem _root_.solution : Formalism.KernelCokernelLengths.CokerSurj :=
  fun O _ M M' _ _ _ _ f f' g hg hc => Formalism.KernelCokernelLengths.KernelCokernelEqualityLemmas.coker O M M' f f' g hg hc
end Formalism.KernelCokernelLengths
