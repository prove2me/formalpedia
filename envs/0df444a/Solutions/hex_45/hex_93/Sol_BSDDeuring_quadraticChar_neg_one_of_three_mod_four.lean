-- Prove2me | solution 1 for BSDDeuring.quadraticChar_neg_one_of_three_mod_four
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T06:04:25.697398+00:00
-- url     : https://prove2.me/submissions/f5dc6e19-cd87-4a77-8788-a04b74fe64bb

import Mathlib.Tactic
import Mathlib.Algebra.Group.EvenFunction
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Definitions.hex_86.hex_24.Def_BSDTwist
import Definitions.hex_d9.hex_e0.Def_BSDDeuring

set_option autoImplicit true
open BSDDeuring
variable (p : ℕ) [Fact p.Prime]
namespace BSDDeuring
theorem _root_.solution (hp : p % 4 = 3) :
    quadraticChar (ZMod p) (-1) = -1 := by
  have hF : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  rw [quadraticChar_neg_one hF, ZMod.card p, ZMod.χ₄_nat_three_mod_four hp]
end BSDDeuring
