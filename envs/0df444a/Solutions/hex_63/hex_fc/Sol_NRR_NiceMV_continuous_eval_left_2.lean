-- Prove2me | solution 2 for NRR.NiceMV.continuous_eval_left
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:50:52.378201+00:00
-- url     : https://prove2.me/submissions/fdeb0cfc-aba8-4713-9273-7df353cbaf12

import Definitions.hex_ba.hex_7b.Def_NRR_Multivalued_SignedInterval
import Definitions.hex_9b.hex_0c.Def_NRR_Multivalued_Nice
set_option autoImplicit true
open NRR
variable {X : Type*} [TopologicalSpace X]
open NRR.NiceMV
theorem solution
    (φ : NiceMV X) :
    Continuous fun x : X => φ.eval x SignedInterval.left := by 
  first | fun_prop | continuity | exact continuous_const | exact continuous_id | (refine continuous_pi fun _ => ?_; fun_prop)
