-- Prove2me | solution 1 for NRR.NiceMV.eval_right_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:51:19.682211+00:00
-- url     : https://prove2.me/submissions/f53eb611-148f-45b3-9aa5-e7a0ab8b9756

import Definitions.hex_ba.hex_7b.Def_NRR_Multivalued_SignedInterval
import Definitions.hex_9b.hex_0c.Def_NRR_Multivalued_Nice

set_option autoImplicit true
open NRR
variable {X : Type*} [TopologicalSpace X]
open NRR.NiceMV
namespace NRR.NiceMV
theorem _root_.solution
    (φ : NiceMV X) (x : X) :
    0 < φ.eval x SignedInterval.right :=
  φ.right_pos x
end NRR.NiceMV
