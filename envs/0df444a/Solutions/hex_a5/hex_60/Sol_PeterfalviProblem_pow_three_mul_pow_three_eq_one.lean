-- Prove2me | solution 1 for PeterfalviProblem.pow_three_mul_pow_three_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:47:49.757789+00:00
-- url     : https://prove2.me/submissions/4b7070f8-874b-4797-ab8b-1abb809d546c

import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Tactic.Group
import Definitions.hex_44.hex_b6.Def_PeterfalviProblem_Proof_GroupIdentities
import Theorems.hex_d2.hex_db.Thm_PeterfalviProblem_pow_three_mul_eq_pow_three_of_commute

set_option autoImplicit false
open PeterfalviProblem
variable {G : Type*} [Group G]
variable {x c g : G}
namespace PeterfalviProblem
theorem _root_.solution (hx : x ^ 3 = 1) (h : Commute c (x⁻¹ * c * x))
    (hg : (x * c) ^ 3 = 1) : (x * c * x) ^ 3 = 1 := by
  rw [pow_three_mul_eq_pow_three_of_commute hx h, hg]
end PeterfalviProblem
