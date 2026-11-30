-- Prove2me | solution 1 for Nikodym.LowerBound.le_r
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:11:02.210673+00:00
-- url     : https://prove2.me/submissions/0bea5bfc-20f1-43da-ad8d-1672de590126

import Mathlib
import Definitions.hex_33.hex_63.Def_Nikodym_LowerBound_Arithmetic_Multiplicity
import Theorems.hex_b3.hex_28.Thm_Nikodym_LowerBound_lt_mul

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
namespace Nikodym.LowerBound
theorem _root_.solution (a M L : ℕ) (hL : 0 < L) (hLM : L ≤ M) :
    a ≤ a * M / L + 1 := by
  have hlt : a * L < (a * M / L + 1) * L :=
    (Nat.mul_le_mul_left a hLM).trans_lt (lt_mul a M L hL)
  exact Nat.le_of_lt (Nat.lt_of_mul_lt_mul_right hlt)
end Nikodym.LowerBound
