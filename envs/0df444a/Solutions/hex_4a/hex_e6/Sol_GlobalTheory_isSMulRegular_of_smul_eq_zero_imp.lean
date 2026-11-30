-- Prove2me | solution 1 for GlobalTheory.isSMulRegular_of_smul_eq_zero_imp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T13:17:26.641422+00:00
-- url     : https://prove2.me/submissions/d8ea8e6e-cb81-4a42-ae8e-960241a847f5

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
theorem _root_.solution {A X : Type} [CommRing A] [AddCommGroup X] [Module A X]
    (f : A) (h : ∀ x : X, f • x = 0 → x = 0) : IsSMulRegular X f := by
  intro a b hab
  have : f • (a - b) = 0 := by rw [smul_sub]; exact sub_eq_zero.mpr hab
  exact sub_eq_zero.mp (h _ this)
end GlobalTheory
