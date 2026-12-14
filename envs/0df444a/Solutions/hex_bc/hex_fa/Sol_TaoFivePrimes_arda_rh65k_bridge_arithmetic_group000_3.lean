-- Prove2me | solution 3 for TaoFivePrimes.arda_rh65k_bridge_arithmetic_group000
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:53:43.896919+00:00
-- url     : https://prove2.me/submissions/b5d425e5-19c5-4c18-98d1-7faefa5e2569

import Definitions.hex_7b.hex_f6.Def_ArdaRH65K_BridgeData000
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution :
    (RS5.bandOK RH65K_Bridge_0000.samples = true ∧ RS5.chgBy RS5.Sample.pos RH65K_Bridge_0000.samples = 127) ∧
    (RS5.bandOK RH65K_Bridge_0001.samples = true ∧ RS5.chgBy RS5.Sample.pos RH65K_Bridge_0001.samples = 127) ∧
    (RS5.bandOK RH65K_Bridge_0002.samples = true ∧ RS5.chgBy RS5.Sample.pos RH65K_Bridge_0002.samples = 112) := by
  first | rfl | decide
