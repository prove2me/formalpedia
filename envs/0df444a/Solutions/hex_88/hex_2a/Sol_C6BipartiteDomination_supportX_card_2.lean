-- Prove2me | solution 2 for C6BipartiteDomination.supportX_card
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:33:13.428607+00:00
-- url     : https://prove2.me/submissions/9b0a2193-1d07-43f5-b81c-19d9ae572e26

import Definitions.hex_0f.hex_3a.Def_C6BipartiteDomination_A6
import Definitions.hex_40.hex_ca.Def_C6BipartiteDomination_A7
set_option autoImplicit true
open C6BipartiteDomination
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V)
theorem solution (D : Finset V) (w : V) :
    (supportX G D w).card = kCharge G D w := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
