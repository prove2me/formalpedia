-- Prove2me | solution 2 for TaoFivePrimes.arda_rh65k_bridge_arithmetic_group000
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T12:10:23.832873+00:00
-- url     : https://prove2.me/submissions/1b847278-f7d4-44b5-ae86-6420a5f0d907

import Mathlib
import Definitions.hex_7b.hex_f6.Def_ArdaRH65K_BridgeData000
set_option maxRecDepth 50000
theorem solution :
    (RS5.bandOK RH65K_Bridge_0000.samples = true ∧ RS5.chgBy RS5.Sample.pos RH65K_Bridge_0000.samples = 127) ∧
    (RS5.bandOK RH65K_Bridge_0001.samples = true ∧ RS5.chgBy RS5.Sample.pos RH65K_Bridge_0001.samples = 127) ∧
    (RS5.bandOK RH65K_Bridge_0002.samples = true ∧ RS5.chgBy RS5.Sample.pos RH65K_Bridge_0002.samples = 112) := by
  try intros
  first
  | rfl
  | decide
  | norm_num
  | simp
  | (dsimp only; first | rfl | decide | norm_num | simp)
  | omega
  | grind
  | aesop
