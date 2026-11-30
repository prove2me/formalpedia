-- Prove2me | solution 1 for FirstPassageLinearTransport.two_mul_shortcut
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T11:21:09.0448+00:00
-- url     : https://prove2.me/submissions/0b4be901-583f-4a90-92fa-eaba10a0700b

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.NormNum.Parity
import Definitions.hex_9e.hex_97.Def_FirstPassageLinearTransport_Basic
import Definitions.hex_83.hex_62.Def_FirstPassageLinearTransport_Parity
import Theorems.hex_d9.hex_17.Thm_FirstPassageLinearTransport_mem_dyadicShell
import Theorems.hex_1e.hex_27.Thm_FirstPassageLinearTransport_oddCount_zero
import Theorems.hex_23.hex_f4.Thm_FirstPassageLinearTransport_orbit_zero
import Theorems.hex_b4.hex_93.Thm_FirstPassageLinearTransport_parityBit_zero
import Theorems.hex_69.hex_4c.Thm_FirstPassageLinearTransport_shortcut_zero
attribute [local simp] FirstPassageLinearTransport.mem_dyadicShell
attribute [local simp] FirstPassageLinearTransport.oddCount_zero
attribute [local simp] FirstPassageLinearTransport.orbit_zero
attribute [local simp] FirstPassageLinearTransport.parityBit_zero
attribute [local simp] FirstPassageLinearTransport.shortcut_zero



set_option autoImplicit true
open FirstPassageLinearTransport
open scoped BigOperators
namespace FirstPassageLinearTransport
theorem _root_.solution (n : ℕ) :
    2 * shortcut n = 3 ^ (n % 2) * n + n % 2 := by
  rcases Nat.mod_two_eq_zero_or_one n with hn | hn
  · simp [hn, two_mul_shortcut_of_even hn]
  · simp [hn, two_mul_shortcut_of_odd hn]
end FirstPassageLinearTransport
