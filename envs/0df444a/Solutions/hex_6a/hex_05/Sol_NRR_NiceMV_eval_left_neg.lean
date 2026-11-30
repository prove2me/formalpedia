-- Prove2me | solution 1 for NRR.NiceMV.eval_left_neg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:51:03.318556+00:00
-- url     : https://prove2.me/submissions/9dd09763-e53b-47ff-bc84-01b7ab885fe9

import Definitions.hex_ba.hex_7b.Def_NRR_Multivalued_SignedInterval
import Definitions.hex_9b.hex_0c.Def_NRR_Multivalued_Nice

set_option autoImplicit true
open NRR
variable {X : Type*} [TopologicalSpace X]
open NRR.NiceMV
namespace NRR.NiceMV
theorem _root_.solution
    (φ : NiceMV X) (x : X) :
    φ.eval x SignedInterval.left < 0 :=
  φ.left_neg x
end NRR.NiceMV
