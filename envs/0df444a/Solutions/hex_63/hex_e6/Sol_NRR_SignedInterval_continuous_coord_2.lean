-- Prove2me | solution 2 for NRR.SignedInterval.continuous_coord
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:39:04.385779+00:00
-- url     : https://prove2.me/submissions/80c80521-974e-48dc-bcf4-97282c869840

import Definitions.hex_1f.hex_92.Def_NRR_Multivalued_PhaseInterfaces
import Definitions.hex_ba.hex_7b.Def_NRR_Multivalued_SignedInterval
set_option autoImplicit true
open NRR
open NRR.SignedInterval
theorem solution : Continuous (coord : SignedInterval → ℝ) := by 
  first | fun_prop | continuity | exact continuous_const | exact continuous_id | (refine continuous_pi fun _ => ?_; fun_prop)
