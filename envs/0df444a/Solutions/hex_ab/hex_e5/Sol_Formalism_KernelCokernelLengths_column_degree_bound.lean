-- Prove2me | solution 1 for Formalism.KernelCokernelLengths.column_degree_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T04:55:02.042674+00:00
-- url     : https://prove2.me/submissions/212a4c01-ab17-4849-bdf1-7898deb36dd1

import Definitions.hex_73.hex_38.Def_Formalism_JumpKernelCokernel_Statement
import Definitions.hex_c3.hex_88.Def_Formalism_JumpKernelCokernel_JumpShiftProofs_ColumnDegreeBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.KernelCokernelLengths
namespace Formalism.KernelCokernelLengths
theorem _root_.solution : CDge := by
  intro ℓ hℓ bi S η h hh
  have h2 : bi + S + η ≤ h + η := by omega
  gcongr
  all_goals first
    | exact_mod_cast h2
    | (rw [sub_nonneg]; exact_mod_cast (by omega : 1 ≤ ℓ))
    | (rw [sub_pos]; exact_mod_cast (by omega : 1 < ℓ))
end Formalism.KernelCokernelLengths
