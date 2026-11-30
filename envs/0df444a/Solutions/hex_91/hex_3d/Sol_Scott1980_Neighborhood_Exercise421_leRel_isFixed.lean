-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise421.leRel_isFixed
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:37:09.688869+00:00
-- url     : https://prove2.me/submissions/1b73f449-759d-4e4f-a952-04334f34ece9

import Definitions.hex_04.hex_db.Def_Scott1980_Neighborhood_Exercise414
import Mathlib.Tactic
import Definitions.hex_08.hex_76.Def_Scott1980_Neighborhood_Exercise421

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise421
open Scott1980.Neighborhood.Exercise414
namespace Scott1980.Neighborhood.Exercise421
theorem _root_.solution : leOp leRel = leRel := by
  apply Set.Subset.antisymm
  · rintro ⟨n, m⟩ (h | ⟨k, hk, rfl⟩)
    · exact le_of_eq (h : n = m)
    · exact Nat.le_succ_of_le (hk : n ≤ k)
  · rintro ⟨n, m⟩ (h : n ≤ m)
    rcases Nat.eq_or_lt_of_le h with h' | h'
    · exact Or.inl h'
    · refine Or.inr ⟨m - 1, ?_, ?_⟩
      · change n ≤ m - 1; omega
      · omega
end Scott1980.Neighborhood.Exercise421
