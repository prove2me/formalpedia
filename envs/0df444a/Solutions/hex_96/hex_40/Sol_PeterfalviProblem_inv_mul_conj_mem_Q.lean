-- Prove2me | solution 1 for PeterfalviProblem.inv_mul_conj_mem_Q
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:48:43.457015+00:00
-- url     : https://prove2.me/submissions/dba324a9-c6d4-41bc-82d7-b0d4f2029e00

import Definitions.hex_10.hex_42.Def_PeterfalviProblem_Basic_Witness
import Definitions.hex_44.hex_b6.Def_PeterfalviProblem_Proof_GroupIdentities
import Definitions.hex_8c.hex_97.Def_PeterfalviProblem_Proof_CubeRelation
import Theorems.hex_29.hex_26.Thm_PeterfalviProblem_conj_mem_Q
import Theorems.hex_04.hex_a8.Thm_PeterfalviProblem_normOneMulAction_apply
attribute [local simp] PeterfalviProblem.normOneMulAction_apply



set_option autoImplicit false
open PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]
namespace PeterfalviProblem
theorem _root_.solution (data : Witness p q G) :
    data.s⁻¹ * MulAut.conj data.y data.s ∈ data.Q := by
  have h1 : data.s⁻¹ * data.y * data.s ∈ data.Q := conj_mem_Q data data.y data.y_mem_Q
  have h2 : data.s⁻¹ * MulAut.conj data.y data.s
      = (data.s⁻¹ * data.y * data.s) * data.y⁻¹ := by
    simp only [MulAut.conj_apply]
    group
  rw [h2]
  exact data.Q.mul_mem h1 (data.Q.inv_mem data.y_mem_Q)
end PeterfalviProblem
