-- Prove2me | solution 2 for Nikodym.LowerBound.lt_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T16:33:59.080078+00:00
-- url     : https://prove2.me/submissions/2c797b02-1e4b-44c8-b974-1ab49ea58db6

import Mathlib
import Definitions.hex_33.hex_63.Def_Nikodym_LowerBound_Arithmetic_Multiplicity

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
namespace Nikodym.LowerBound
theorem _root_.solution (a M L : ℕ) (hL : 0 < L) :
    a * M < (a * M / L + 1) * L := by
  rw [add_one_mul]
  exact Nat.lt_div_mul_add hL
end Nikodym.LowerBound
