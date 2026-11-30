-- Prove2me | solution 1 for Formalism.KernelCokernelLengths.TorsionKernelLengthLemmas.psi_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T20:49:43.51358+00:00
-- url     : https://prove2.me/submissions/cc69cd6e-5d10-48a9-b32d-2098d3b9d93a

import Definitions.hex_73.hex_38.Def_Formalism_JumpKernelCokernel_Statement
import Definitions.hex_3b.hex_8c.Def_Formalism_JumpKernelCokernel_JumpShiftProofs_TorsKer

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.KernelCokernelLengths Formalism.KernelCokernelLengths.TorsionKernelLengthLemmas
open PowerSeries
variable {O : Type} [CommRing O] (ℓ : O) (n k : ℕ)
namespace Formalism.KernelCokernelLengths.TorsionKernelLengthLemmas
theorem _root_.solution (P : Polynomial O) :
    ψ ℓ n k P = P.eval₂ (algebraMap O (PowerSeries O ⧸ J ℓ n k)) (Ideal.Quotient.mk (J ℓ n k) X) := rfl
end Formalism.KernelCokernelLengths.TorsionKernelLengthLemmas
