-- Prove2me | solution 2 for Formalism.KernelCokernelLengths.TorsionKernelLengthLemmas.alg_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:04:37.811825+00:00
-- url     : https://prove2.me/submissions/00c7e6b3-43a0-4795-9c82-e289c21f8715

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
theorem solution (a : O) :
    algebraMap O (PowerSeries O ⧸ J ℓ n k) a = Ideal.Quotient.mk (J ℓ n k) (C a) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
