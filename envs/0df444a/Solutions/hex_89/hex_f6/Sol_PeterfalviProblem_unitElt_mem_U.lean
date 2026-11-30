-- Prove2me | solution 1 for PeterfalviProblem.unitElt_mem_U
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:31:44.833924+00:00
-- url     : https://prove2.me/submissions/0e381cc4-c5b0-4fc2-aede-43c19a48d780

import Definitions.hex_8c.hex_97.Def_PeterfalviProblem_Proof_CubeRelation
import Definitions.hex_11.hex_00.Def_PeterfalviProblem_Proof_FieldLayers

set_option autoImplicit false
open PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]
namespace PeterfalviProblem
theorem _root_.solution (data : Witness p q G) (u : normOneUnits p q) :
    unitElt data u ∈ data.U := by
  rw [← data.sigma_U_eq_U]
  exact ⟨SemidirectProduct.inr u, ⟨u, rfl⟩, rfl⟩
end PeterfalviProblem
