-- Prove2me | solution 1 for GlobalTheory.rTensor_lsmul_apply_eq_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T13:29:29.301466+00:00
-- url     : https://prove2.me/submissions/bc2d4ec7-9486-409e-8769-063a6e5088c1

import Mathlib
import Definitions.hex_e2.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulRegularTensorOfQuotientFlat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {A X Y : Type} [CommRing A] [AddCommGroup X] [Module A X]
    [AddCommGroup Y] [Module A Y] (f : A) (t : X ⊗[A] Y) :
    (LinearMap.lsmul A X f).rTensor Y t = f • t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp [TensorProduct.smul_tmul']
  | add a b ha hb => simp [ha, hb, smul_add]
end GlobalTheory
