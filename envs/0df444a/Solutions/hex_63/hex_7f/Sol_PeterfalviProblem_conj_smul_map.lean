-- Prove2me | solution 1 for PeterfalviProblem.conj_smul_map
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:46:41.279122+00:00
-- url     : https://prove2.me/submissions/757196c7-b5f5-4303-b7be-5d999273f3a2

import Definitions.hex_0a.hex_e9.Def_PeterfalviProblem_Basic_FrobeniusGroup
import Definitions.hex_10.hex_42.Def_PeterfalviProblem_Basic_Witness
import Theorems.hex_04.hex_a8.Thm_PeterfalviProblem_normOneMulAction_apply
attribute [local simp] PeterfalviProblem.normOneMulAction_apply



set_option autoImplicit false
open PeterfalviProblem
open scoped Pointwise
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]
namespace PeterfalviProblem
theorem _root_.solution {H : Type*} [Group H] (g : G) (K : Subgroup H) (f : H →* G) :
    MulAut.conj g • K.map f = K.map ((MulAut.conj g).toMonoidHom.comp f) := by
  ext z
  simp only [Subgroup.mem_smul_pointwise_iff_exists, Subgroup.mem_map, MonoidHom.coe_comp,
    MulEquiv.coe_toMonoidHom, Function.comp_apply, MulAut.smul_def]
  constructor
  · rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩
    exact ⟨k, hk, rfl⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨f k, ⟨k, hk, rfl⟩, rfl⟩
end PeterfalviProblem
