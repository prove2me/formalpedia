-- Prove2me | solution 2 for GlobalTheory.DualFibreRank.cmp_natural
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:17:04.191809+00:00
-- url     : https://prove2.me/submissions/26a0fe89-5c50-4637-b7b4-b1305aaa8e1e

import Mathlib
import Definitions.hex_9b.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankDualAndRangeDualMapBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
open GlobalTheory GlobalTheory.DualFibreRank
variable {O : Type} [CommRing O] (A : Type) [CommRing A] [Algebra O A]
variable {M N : Type} [AddCommGroup M] [Module O M] [AddCommGroup N] [Module O N]
theorem solution (f : M →ₗ[O] N) :
    cmp A M ∘ₗ f.dualMap.baseChange A = (f.baseChange A).dualMap ∘ₗ cmp A N := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
