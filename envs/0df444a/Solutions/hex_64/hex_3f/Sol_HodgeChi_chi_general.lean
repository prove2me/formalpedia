-- Prove2me | solution 1 for HodgeChi.chi_general
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T06:09:56.914167+00:00
-- url     : https://prove2.me/submissions/cf65edb4-6007-49e8-8e0e-1320b98c0a08

import Mathlib.Tactic
import Definitions.hex_8b.hex_5f.Def_HodgeMathlib

set_option autoImplicit true
open HodgeChi
namespace HodgeChi
theorem _root_.solution (d : ℚ) (n : ℕ) :
    (1 - d) ^ (n + 2) - 1 + ((n : ℚ) + 2) * d
      = ∑ k ∈ Finset.range (n + 1), ((n + 2).choose (k + 2) : ℚ) * (-d) ^ (k + 2) := by
  have key : (1 - d) ^ (n + 2)
      = ∑ k ∈ Finset.range (n + 3), ((n + 2).choose k : ℚ) * (-d) ^ k := by
    rw [sub_eq_add_neg, add_comm, add_pow]
    apply Finset.sum_congr rfl
    intro k _
    rw [one_pow, mul_one]
    ring
  rw [key, Finset.sum_range_succ', Finset.sum_range_succ']
  simp [Nat.choose_one_right]
end HodgeChi
