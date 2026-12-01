-- Prove2me | solution 1 for BSDDeuring.a_p_one_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T06:09:11.603716+00:00
-- url     : https://prove2.me/submissions/67f43022-9837-485f-88af-890b152927ea

import Mathlib.Tactic
import Mathlib.Algebra.Group.EvenFunction
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Definitions.hex_86.hex_24.Def_BSDTwist
import Definitions.hex_d9.hex_e0.Def_BSDDeuring
import Theorems.hex_d9.hex_c3.Thm_BSDDeuring_a_p_eq_zero

set_option autoImplicit true
open BSDDeuring
variable (p : ℕ) [Fact p.Prime]
namespace BSDDeuring
theorem _root_.solution (hp : p % 4 = 3) : BSDTwist.a_p 1 p = 0 := a_p_eq_zero p 1 hp
end BSDDeuring
