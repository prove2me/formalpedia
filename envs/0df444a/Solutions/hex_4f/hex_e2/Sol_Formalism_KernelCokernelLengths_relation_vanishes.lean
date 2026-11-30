-- Prove2me | solution 1 for Formalism.KernelCokernelLengths.relation_vanishes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T00:44:57.540346+00:00
-- url     : https://prove2.me/submissions/3022c69d-c83b-49d6-801c-cc2c85391820

import Definitions.hex_73.hex_38.Def_Formalism_JumpKernelCokernel_Statement
import Definitions.hex_72.hex_d9.Def_Formalism_TruncatedSeriesCounting_TruncatedSeriesProofs_TruncZero
import Definitions.hex_e7.hex_1d.Def_Formalism_JumpKernelCokernel_JumpShiftProofs_RelZero
import Theorems.hex_83.hex_e8.Thm_Formalism_TruncatedSeriesCounting_R9_pow_mem_span_pow_mul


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
theorem _root_.solution : RelZero := by
  intro R _ u π₀ q ℓ h η y hℓ hη hy
  apply Formalism.TruncatedSeriesCounting.R9.pow_mem_span_pow_mul R u π₀ q ℓ (h / (ℓ - 1) + 1) η y hy
  have hpos : 0 < ℓ - 1 := by omega
  have h1 : h < (ℓ - 1) * (h / (ℓ - 1) + 1) := Nat.lt_mul_div_succ h hpos
  have h2 : (ℓ - 1) * (h / (ℓ - 1) + 1) ≤ (ℓ - 1) * y := Nat.mul_le_mul_left _ hy
  omega
end Formalism.KernelCokernelLengths
