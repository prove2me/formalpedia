-- Prove2me | solution 1 for PeterfalviProblem.conj_layerFieldHom_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:48:44.020737+00:00
-- url     : https://prove2.me/submissions/0488a7d7-8c5b-4055-945d-d65f97bf1d6c

import Definitions.hex_1f.hex_95.Def_PeterfalviProblem_Algebra_InverseClosedSubgroup
import Definitions.hex_11.hex_00.Def_PeterfalviProblem_Proof_FieldLayers
import Definitions.hex_a8.hex_fa.Def_PeterfalviProblem_Proof_CommutingSubgroup
import Theorems.hex_c1.hex_57.Thm_PeterfalviProblem_conjGen_def
import Theorems.hex_cb.hex_14.Thm_PeterfalviProblem_conjGen_pow_three
import Theorems.hex_18.hex_d6.Thm_PeterfalviProblem_layerFieldHom_apply
import Theorems.hex_04.hex_a8.Thm_PeterfalviProblem_normOneMulAction_apply
import Theorems.hex_9b.hex_38.Thm_PeterfalviProblem_normOneVal_inv
import Theorems.hex_a7.hex_0f.Thm_PeterfalviProblem_normOneVal_mul
import Theorems.hex_3e.hex_a6.Thm_PeterfalviProblem_normOneVal_pow
attribute [local simp] PeterfalviProblem.conjGen_def
attribute [local simp] PeterfalviProblem.layerFieldHom_apply
attribute [local simp] PeterfalviProblem.normOneMulAction_apply
attribute [local simp] PeterfalviProblem.normOneVal_inv
attribute [local simp] PeterfalviProblem.normOneVal_mul
attribute [local simp] PeterfalviProblem.normOneVal_pow



set_option autoImplicit false
open PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]
namespace PeterfalviProblem
theorem _root_.solution (data : Witness p q G) (hp : p = 3)
    (t : Multiplicative (GaloisField p q)) :
    (conjGen data ^ 2)⁻¹ * layerFieldHom data 1 t * conjGen data ^ 2
      = layerFieldHom data 0 t := by
  have h3 := conjGen_pow_three data hp
  simp only [layerFieldHom_apply, pow_zero, inv_one, one_mul, mul_one, pow_one]
  calc (conjGen data ^ 2)⁻¹ * ((conjGen data)⁻¹ * fieldHom data t * conjGen data)
        * conjGen data ^ 2
      = (conjGen data ^ 3)⁻¹ * fieldHom data t * conjGen data ^ 3 := by group
    _ = fieldHom data t := by rw [h3, inv_one, one_mul, mul_one]
end PeterfalviProblem
