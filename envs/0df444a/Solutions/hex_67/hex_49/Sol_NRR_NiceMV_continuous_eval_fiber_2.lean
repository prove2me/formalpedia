-- Prove2me | solution 2 for NRR.NiceMV.continuous_eval_fiber
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:32:48.565489+00:00
-- url     : https://prove2.me/submissions/de081a7f-c50f-4dc8-bea8-976d532daf7d

import Definitions.hex_9b.hex_0c.Def_NRR_Multivalued_Nice
import Definitions.hex_23.hex_1f.Def_NRR_Multivalued_ZeroSet
set_option autoImplicit true
open NRR
variable {X : Type*} [TopologicalSpace X]
open NRR.NiceMV
theorem solution (φ : NiceMV X) (x : X) :
    Continuous fun y : SignedInterval => φ.eval x y := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold SignedInterval; try unfold eval; first | fun_prop | continuity | measurability | simp_all | aesop)
