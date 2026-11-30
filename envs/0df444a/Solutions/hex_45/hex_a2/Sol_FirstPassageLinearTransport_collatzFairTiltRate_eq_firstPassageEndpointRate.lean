-- Prove2me | solution 1 for FirstPassageLinearTransport.collatzFairTiltRate_eq_firstPassageEndpointRate
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T13:07:27.705994+00:00
-- url     : https://prove2.me/submissions/2382bc3c-5c6d-4dac-ab4e-f18be069cbbe

import Definitions.hex_53.hex_77.Def_FirstPassageLinearTransport_TimeoutCore
import Definitions.hex_7d.hex_01.Def_FirstPassageLinearTransport_FiniteBallot
import Definitions.hex_05.hex_ce.Def_FirstPassageLinearTransport_TimeoutDensity
import Theorems.hex_b8.hex_b4.Thm_FirstPassageLinearTransport_collatzFairTiltRate_eq_entropy
import Theorems.hex_e9.hex_6f.Thm_FirstPassageLinearTransport_endpoint_probability_eq_logThreeTwo


set_option autoImplicit true
open FirstPassageLinearTransport
open scoped BigOperators
noncomputable section
namespace FirstPassageLinearTransport
theorem _root_.solution :
    collatzFairTiltRate = firstPassageEndpointRate := by
  rw [collatzFairTiltRate_eq_entropy, firstPassageEndpointRate,
    binaryBarrierRate, endpoint_probability_eq_logThreeTwo]
  rfl
end FirstPassageLinearTransport
