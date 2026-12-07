-- Prove2me | solution 2 for FirstPassageLinearTransport.card_badTarget
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:15:24.928023+00:00
-- url     : https://prove2.me/submissions/342574ca-9472-4af4-9ea5-a3217374ff10

import Definitions.hex_f9.hex_30.Def_FirstPassageLinearTransport_BarrierDensity
import Definitions.hex_24.hex_fc.Def_FirstPassageLinearTransport_Transport
import Definitions.hex_37.hex_d3.Def_FirstPassageLinearTransport_Pullback
set_option autoImplicit true
open FirstPassageLinearTransport
open scoped Real
noncomputable section
theorem solution (S : Set ℕ) (Y : ℕ) :
    (badTarget S Y).card = badCount S Y := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
