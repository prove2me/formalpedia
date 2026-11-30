-- Prove2me | solution 1 for NRR.SignedInterval.right_ne_left
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:56:42.905007+00:00
-- url     : https://prove2.me/submissions/a2fcf495-1fd2-4801-9ac4-57cfa3fffb11

import Definitions.hex_1f.hex_92.Def_NRR_Multivalued_PhaseInterfaces
import Definitions.hex_ba.hex_7b.Def_NRR_Multivalued_SignedInterval
import Theorems.hex_e6.hex_8b.Thm_NRR_SignedInterval_left_ne_right

set_option autoImplicit true
open NRR
open NRR.SignedInterval
namespace NRR.SignedInterval
theorem _root_.solution : (right : SignedInterval) ≠ left :=
  fun h => left_ne_right h.symm
end NRR.SignedInterval
