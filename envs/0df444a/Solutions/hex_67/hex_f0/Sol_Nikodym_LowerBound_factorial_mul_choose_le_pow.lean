-- Prove2me | solution 1 for Nikodym.LowerBound.factorial_mul_choose_le_pow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:44:32.471054+00:00
-- url     : https://prove2.me/submissions/64d93fc7-bb64-4d57-b80e-cd39b7c78429

import Definitions.hex_b9.hex_a2.Def_Nikodym_LowerBound_Grid_Jets
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_25.hex_27.Def_Nikodym_LowerBound_PrivateFamily
import Definitions.hex_69.hex_24.Def_Nikodym_LowerBound_Counting_Points

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Finset Filter Topology
variable {K : Type*} [Field K] {d : ℕ}
variable {F : Type*} [Field F] [Fintype F] [Algebra F K]
namespace Nikodym.LowerBound
theorem _root_.solution (U k : ℕ) :
    k.factorial * (U + k).choose k ≤ (U + k) ^ k := by
  rw [← Nat.ascFactorial_eq_factorial_mul_choose]
  exact Nat.ascFactorial_le_pow_add U k
end Nikodym.LowerBound
