-- Prove2me | solution 1 for PeterfalviProblem.P_mul_comm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:47:52.763588+00:00
-- url     : https://prove2.me/submissions/cbbd10fb-b5c1-4b10-8dbc-a99888d4c343

import Definitions.hex_10.hex_42.Def_PeterfalviProblem_Basic_Witness
import Definitions.hex_44.hex_b6.Def_PeterfalviProblem_Proof_GroupIdentities
import Definitions.hex_8c.hex_97.Def_PeterfalviProblem_Proof_CubeRelation

set_option autoImplicit false
open PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]
namespace PeterfalviProblem
theorem _root_.solution (data : Witness p q G) {a b : G} (ha : a ∈ data.P)
    (hb : b ∈ data.P) : a * b = b * a := by
  have : IsMulCommutative (normOneFrobeniusKernel p q) := by
    unfold normOneFrobeniusKernel
    infer_instance
  rw [← data.sigma_P_eq_P] at ha hb
  obtain ⟨a', ha', rfl⟩ := ha
  obtain ⟨b', hb', rfl⟩ := hb
  rw [← map_mul, ← map_mul]
  congr 1
  exact setLike_mul_comm (s := normOneFrobeniusKernel p q) ha' hb'
end PeterfalviProblem
