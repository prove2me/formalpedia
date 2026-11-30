-- Prove2me | solution 1 for N4Code.class1_eq5_le_a3xs
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:03:44.193854+00:00
-- url     : https://prove2.me/submissions/70e89c2e-2ed0-4a7d-bda8-33f3e4282586

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI

set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) :
    (∑ w1 ∈ Finset.Icc 1 (count C 1), ∑ w6 ∈ Finset.Icc 0 (count C 6),
        if count C 6 + 2 ≤ 2 * w6 ∧ 2 * w1 + 2 * w6 ≤ count C 1 + count C 6 then
          Nat.choose (count C 1 - 1) (w1 - 1) * Nat.choose (count C 5) (count C 5 / 2) *
            Nat.choose (count C 6) w6
        else 0) ≤
      (∑ w1 ∈ Finset.Icc 1 (count C 1), ∑ w6 ∈ Finset.Icc 0 (count C 6),
        if count C 6 ≤ 2 * w6 ∧ 2 * w1 + count C 6 ≤ 2 * w6 + count C 1 then
          Nat.choose (count C 1 - 1) (w1 - 1) * Nat.choose (count C 5) (count C 5 / 2) *
            Nat.choose (count C 6) w6
        else 0) := by
  apply Finset.sum_le_sum
  intro w1 hw1
  apply Finset.sum_le_sum
  intro w6 hw6
  by_cases h5 : count C 6 + 2 ≤ 2 * w6 ∧ 2 * w1 + 2 * w6 ≤ count C 1 + count C 6
  · rw [if_pos h5]
    have h6ge : count C 6 ≤ 2 * w6 := by omega
    have h16 : 2 * w1 + count C 6 ≤ 2 * w6 + count C 1 := by
      have hZ1 : (2 : ℤ) * w1 + 2 * (w6 : ℤ) ≤ (count C 1 : ℤ) + count C 6 := by
        exact_mod_cast h5.2
      have hZ2 : (count C 6 : ℤ) + 2 ≤ 2 * (w6 : ℤ) := by exact_mod_cast h5.1
      have hZ : (2 : ℤ) * (w1 : ℤ) + (count C 6 : ℤ) ≤ 2 * (w6 : ℤ) + (count C 1 : ℤ) := by omega
      exact_mod_cast hZ
    rw [if_pos ⟨h6ge, h16⟩]
  · rw [if_neg h5]
    exact Nat.zero_le _
end N4Code
