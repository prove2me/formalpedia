-- Prove2me | solution 2 for C6BipartiteDomination.supportB_card
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:34:10.891141+00:00
-- url     : https://prove2.me/submissions/f9f6e0c2-f6a8-4613-8f5d-71ac5c43fef5

import Definitions.hex_0f.hex_3a.Def_C6BipartiteDomination_A6
import Definitions.hex_40.hex_ca.Def_C6BipartiteDomination_A7
set_option autoImplicit true
open C6BipartiteDomination
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V)
theorem solution (D : Finset V) (w : V) :
    (supportB G D w).card = betaCharge G D w := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
