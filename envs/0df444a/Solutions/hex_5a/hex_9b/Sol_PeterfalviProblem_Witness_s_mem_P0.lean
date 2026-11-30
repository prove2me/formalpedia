-- Prove2me | solution 1 for PeterfalviProblem.Witness.s_mem_P0
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:47:05.828526+00:00
-- url     : https://prove2.me/submissions/318a6b61-23ba-49ff-b2f4-f6d79d64e590

import Definitions.hex_0a.hex_e9.Def_PeterfalviProblem_Basic_FrobeniusGroup
import Definitions.hex_10.hex_42.Def_PeterfalviProblem_Basic_Witness
import Theorems.hex_32.hex_f5.Thm_PeterfalviProblem_primeLineGenerator_mem


set_option autoImplicit false
open PeterfalviProblem
open scoped Pointwise
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]
open PeterfalviProblem.Witness
namespace PeterfalviProblem.Witness
theorem _root_.solution (data : Witness p q G) : data.s ∈ data.P0 := by
  rw [← data.sigma_P0_eq_P0]
  exact ⟨primeLineGenerator p q, primeLineGenerator_mem p q, rfl⟩
end PeterfalviProblem.Witness
