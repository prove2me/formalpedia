-- Prove2me | solution 2 for GlobalTheory.rTensor_lsmul_apply_eq_smul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:25:14.879672+00:00
-- url     : https://prove2.me/submissions/4cdf851b-112f-4b66-8806-00eca24d26af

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
theorem solution {A X Y : Type} [CommRing A] [AddCommGroup X] [Module A X]
    [AddCommGroup Y] [Module A Y] (f : A) (t : X ⊗[A] Y) :
    (LinearMap.lsmul A X f).rTensor Y t = f • t := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _ | simp
