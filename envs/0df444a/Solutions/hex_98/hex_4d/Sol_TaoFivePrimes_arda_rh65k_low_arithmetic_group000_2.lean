-- Prove2me | solution 2 for TaoFivePrimes.arda_rh65k_low_arithmetic_group000
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:54:31.556529+00:00
-- url     : https://prove2.me/submissions/222c9e74-7f3e-4096-9a74-4b20306551c4

import Definitions.hex_46.hex_99.Def_ArdaRH65K_LowData000
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution :
    (RS5.bandOK RH65K_Low_0000.samples = true ∧ RS5.chgBy RS5.Sample.pos RH65K_Low_0000.samples = 127) ∧
    (RS5.bandOK RH65K_Low_0001.samples = true ∧ RS5.chgBy RS5.Sample.pos RH65K_Low_0001.samples = 127) ∧
    (RS5.bandOK RH65K_Low_0002.samples = true ∧ RS5.chgBy RS5.Sample.pos RH65K_Low_0002.samples = 127) ∧
    (RS5.bandOK RH65K_Low_0003.samples = true ∧ RS5.chgBy RS5.Sample.pos RH65K_Low_0003.samples = 127) ∧
    (RS5.bandOK RH65K_Low_0004.samples = true ∧ RS5.chgBy RS5.Sample.pos RH65K_Low_0004.samples = 127) ∧
    (RS5.bandOK RH65K_Low_0005.samples = true ∧ RS5.chgBy RS5.Sample.pos RH65K_Low_0005.samples = 127) ∧
    (RS5.bandOK RH65K_Low_0006.samples = true ∧ RS5.chgBy RS5.Sample.pos RH65K_Low_0006.samples = 127) ∧
    (RS5.bandOK RH65K_Low_0007.samples = true ∧ RS5.chgBy RS5.Sample.pos RH65K_Low_0007.samples = 127) := by
  first | rfl | decide
