-- Prove2me | solution 1 for Formalism.KernelCokernelLengths.RowDegreeJointLemmas.aR_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T21:44:38.129628+00:00
-- url     : https://prove2.me/submissions/cb1a2785-39f6-4042-8fef-e1be01b0c792

import Definitions.hex_fd.hex_3b.Def_Formalism_JumpKernelCokernel_LemmaDJoint
import Definitions.hex_c3.hex_06.Def_Formalism_JumpKernelCokernel_JumpShiftProofs_ThickB
import Definitions.hex_ac.hex_dd.Def_Formalism_JumpKernelCokernel_JumpShiftProofs_ExpRowD
import Definitions.hex_d7.hex_34.Def_Formalism_JumpKernelCokernel_JumpShiftProofs_RowDJoint

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.KernelCokernelLengths Formalism.KernelCokernelLengths.RowDegreeJointLemmas
namespace Formalism.KernelCokernelLengths.RowDegreeJointLemmas
theorem _root_.solution (ℓ : ℕ) (hℓ : 11 ≤ ℓ) (H : ℕ) : 0 ≤ Formalism.TruncatedSeriesCounting.RamifiedCoefficientChains.aR ℓ H := by
  unfold Formalism.TruncatedSeriesCounting.RamifiedCoefficientChains.aR Formalism.TruncatedSeriesCounting.RamifiedCoefficientChains.lam
  have hl : (1:ℝ) < ℓ := by exact_mod_cast (by omega : 1 < ℓ)
  have t1 : 0 ≤ (H : ℝ) * (2 * (ℓ : ℝ) - 1) / ((ℓ : ℝ) - 1) ^ 2 :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) (sq_nonneg _)
  have t2 : 0 ≤ Real.logb (ℓ : ℝ) (2 * (H : ℝ)) := by
    rcases Nat.eq_zero_or_pos H with h0 | h0
    · simp [h0]
    · have : (1:ℝ) ≤ H := by exact_mod_cast h0
      exact Real.logb_nonneg hl (by linarith)
  linarith
end Formalism.KernelCokernelLengths.RowDegreeJointLemmas
