-- Prove2me | solution 1 for Formalism.KernelCokernelLengths.torsion_kernel_sum_length
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T00:39:51.577961+00:00
-- url     : https://prove2.me/submissions/432b9529-d196-4913-aae7-0bdf3c8c3aa7

import Definitions.hex_73.hex_38.Def_Formalism_JumpKernelCokernel_Statement
import Definitions.hex_dd.hex_91.Def_Formalism_JumpKernelCokernel_JumpShiftProofs_TorsKerSum
import Theorems.hex_8f.hex_6e.Thm_Formalism_KernelCokernelLengths_TorsionKernelSumLemmas_single
import Theorems.hex_01.hex_e3.Thm_Formalism_KernelCokernelLengths_TorsionKernelSumLemmas_ker_pi_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.KernelCokernelLengths.TorsionKernelSumLemmas
namespace Formalism.KernelCokernelLengths
theorem _root_.solution : Formalism.KernelCokernelLengths.TorsKerSum := by
  unfold Formalism.KernelCokernelLengths.TorsKerSum
  intro O _ _ _ ℓ hℓ m k n
  calc _ ≤ ∑ j : Fin m, Module.length O (LinearMap.ker (LinearMap.mulLeft O
        (Ideal.Quotient.mk (J ℓ (n j) k) ((PowerSeries.X : PowerSeries O) - PowerSeries.C ℓ)))) :=
        Formalism.KernelCokernelLengths.TorsionKernelSumLemmas.ker_pi_le _ _
    _ ≤ ∑ _j : Fin m, (k : ℕ∞) * Module.length O (O ⧸ Ideal.span {ℓ}) :=
        Finset.sum_le_sum fun j _ => Formalism.KernelCokernelLengths.TorsionKernelSumLemmas.single ℓ (n j) k hℓ
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring
end Formalism.KernelCokernelLengths
