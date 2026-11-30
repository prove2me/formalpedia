-- Prove2me | solution 2 for Scott1980.Neighborhood.Exercise417.fixedPoint_not_unique
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:32:21.152992+00:00
-- url     : https://prove2.me/submissions/05738e7f-d2f4-45f8-a2f4-d49e41905e9a

import Definitions.hex_04.hex_db.Def_Scott1980_Neighborhood_Exercise414
import Mathlib.Algebra.Group.Submonoid.Basic
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Nat.Defs
import Definitions.hex_85.hex_e6.Def_Scott1980_Neighborhood_Exercise417
import Theorems.hex_b4.hex_3e.Thm_Scott1980_Neighborhood_Exercise417_F_univ
import Theorems.hex_fc.hex_27.Thm_Scott1980_Neighborhood_Exercise417_F_one_one_singleton

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise417
open Pointwise
open Scott1980.Neighborhood.Exercise414
variable {S : Type*} [Monoid S]
namespace Scott1980.Neighborhood.Exercise417
theorem _root_.solution :
    ∃ x y : Set ℕ, F 1 1 x = x ∧ F 1 1 y = y ∧ x ≠ y := by
  refine ⟨{1}, Set.univ, F_one_one_singleton, F_univ 1 1, ?_⟩
  intro h
  have h2 : (2 : ℕ) ∈ ({1} : Set ℕ) := by rw [h]; exact Set.mem_univ 2
  simp at h2
end Scott1980.Neighborhood.Exercise417
