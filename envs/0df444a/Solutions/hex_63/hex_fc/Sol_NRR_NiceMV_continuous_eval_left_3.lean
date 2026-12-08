-- Prove2me | solution 3 for NRR.NiceMV.continuous_eval_left
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:32:48.565942+00:00
-- url     : https://prove2.me/submissions/6e89daa6-e0c1-483a-947c-b41b6bcf4d9c

import Definitions.hex_ba.hex_7b.Def_NRR_Multivalued_SignedInterval
import Definitions.hex_9b.hex_0c.Def_NRR_Multivalued_Nice
set_option autoImplicit true
open NRR
variable {X : Type*} [TopologicalSpace X]
open NRR.NiceMV
theorem solution
    (φ : NiceMV X) :
    Continuous fun x : X => φ.eval x SignedInterval.left := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold eval; try unfold SignedInterval.left; first | fun_prop | continuity | measurability | simp_all | aesop)
