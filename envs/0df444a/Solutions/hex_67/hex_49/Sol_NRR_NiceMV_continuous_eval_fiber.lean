-- Prove2me | solution 1 for NRR.NiceMV.continuous_eval_fiber
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:53:47.94413+00:00
-- url     : https://prove2.me/submissions/7be0963f-0c96-4256-9c16-9bd8f66a1c2b

import Definitions.hex_9b.hex_0c.Def_NRR_Multivalued_Nice
import Definitions.hex_23.hex_1f.Def_NRR_Multivalued_ZeroSet
import Theorems.hex_ca.hex_97.Thm_NRR_NiceMV_continuous_eval
import Theorems.hex_43.hex_c0.Thm_NRR_SignedInterval_continuous_vertical


set_option autoImplicit true
open NRR
variable {X : Type*} [TopologicalSpace X]
open NRR.NiceMV
namespace NRR.NiceMV
theorem _root_.solution (φ : NiceMV X) (x : X) :
    Continuous fun y : SignedInterval => φ.eval x y :=
  φ.continuous_eval.comp (SignedInterval.continuous_vertical x)
end NRR.NiceMV
