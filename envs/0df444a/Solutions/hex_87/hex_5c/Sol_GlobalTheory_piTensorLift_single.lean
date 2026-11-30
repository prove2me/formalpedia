-- Prove2me | solution 1 for GlobalTheory.piTensorLift_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:26:19.216019+00:00
-- url     : https://prove2.me/submissions/2bb9f992-4696-45d1-8060-31dd55ead53d

import Mathlib
import Definitions.hex_c7.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_PiTensorLiftCompSingle

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct PiTensorProduct
open GlobalTheory
noncomputable section
universe u v w
variable {A : Type u} [CommRing A] {σ : Type w} [Fintype σ] [DecidableEq σ] {X : σ → Type v}
  [∀ s, CommRing (X s)] [∀ s, Algebra A (X s)] {S : Type*} [CommRing S] [Algebra A S]
namespace GlobalTheory
theorem _root_.solution (f : ∀ s, X s →ₐ[A] S) (s : σ) (x : X s) :
    piTensorLift f (singleAlgHom s x) = f s x := congr($(piTensorLift_comp_single f s) x)
end GlobalTheory
