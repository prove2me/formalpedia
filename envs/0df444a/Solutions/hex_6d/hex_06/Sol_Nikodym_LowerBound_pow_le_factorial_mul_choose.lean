-- Prove2me | solution 1 for Nikodym.LowerBound.pow_le_factorial_mul_choose
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:44:30.735756+00:00
-- url     : https://prove2.me/submissions/711ad8c9-52a1-4b21-a8f4-abbb7c019e8f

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
theorem _root_.solution (r k : ℕ) :
    r ^ k ≤ k.factorial * (r + k - 1).choose k := by
  rw [← Nat.ascFactorial_eq_factorial_mul_choose']
  exact Nat.pow_succ_le_ascFactorial r k
end Nikodym.LowerBound
