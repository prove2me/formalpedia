-- Prove2me | solution 1 for N4Code.cast_half_sub
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:19:24.603574+00:00
-- url     : https://prove2.me/submissions/258a9f67-d97f-4eb0-bdfe-ea2650ea7ad5

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
namespace N4Code
theorem _root_.solution (n1 n2 : ℕ) (hge : n2 ≤ n1) (hpar : Even n1 ↔ Even n2) :
    (((n1 - n2) / 2 : ℕ) : ℚ) = ((n1 : ℚ) - n2) / 2 := by
  by_cases h1 : Even n1
  · have h2 : Even n2 := hpar.mp h1
    rcases h1 with ⟨a, ha⟩
    rcases h2 with ⟨b, hb⟩
    have hab : b ≤ a := by omega
    have hsub : n1 - n2 = 2 * (a - b) := by
      rw [ha, hb]
      omega
    rw [hsub, ha, hb]
    norm_num [Nat.cast_mul, Nat.cast_sub hab]
    ring
  · have ho1 : Odd n1 := Nat.not_even_iff_odd.mp h1
    have ho2 : Odd n2 := Nat.not_even_iff_odd.mp (fun h => h1 (hpar.mpr h))
    rcases ho1 with ⟨a, ha⟩
    rcases ho2 with ⟨b, hb⟩
    have hab : b ≤ a := by omega
    have hsub : n1 - n2 = 2 * (a - b) := by
      rw [ha, hb]
      omega
    rw [hsub, ha, hb]
    norm_num [Nat.cast_mul, Nat.cast_sub hab]
    ring
end N4Code
