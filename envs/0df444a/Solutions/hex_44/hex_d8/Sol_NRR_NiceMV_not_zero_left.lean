-- Prove2me | solution 1 for NRR.NiceMV.not_zero_left
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:54:55.889807+00:00
-- url     : https://prove2.me/submissions/ce672db8-1ff3-47fd-8d30-b15ebd069054

import Definitions.hex_9b.hex_0c.Def_NRR_Multivalued_Nice
import Definitions.hex_23.hex_1f.Def_NRR_Multivalued_ZeroSet
import Theorems.hex_6a.hex_05.Thm_NRR_NiceMV_eval_left_neg


set_option autoImplicit true
open NRR
variable {X : Type*} [TopologicalSpace X]
open NRR.NiceMV
namespace NRR.NiceMV
theorem _root_.solution
    (φ : NiceMV X) (x : X) :
    ¬ φ.Zero x SignedInterval.left :=
  fun h => (ne_of_lt (φ.eval_left_neg x)) h
end NRR.NiceMV
