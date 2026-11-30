-- Prove2me | solution 1 for PeterfalviProblem.layerFieldHom_two_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:51:59.612845+00:00
-- url     : https://prove2.me/submissions/6a24b2c4-4c09-4ca7-a91a-469bf5d7e82e

import Definitions.hex_8c.hex_97.Def_PeterfalviProblem_Proof_CubeRelation
import Definitions.hex_11.hex_00.Def_PeterfalviProblem_Proof_FieldLayers
import Theorems.hex_9d.hex_ef.Thm_PeterfalviProblem_layered_relation_field
import Theorems.hex_8a.hex_0d.Thm_PeterfalviProblem_normOneUnits_pow_cube

set_option autoImplicit false
open PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]
namespace PeterfalviProblem
theorem _root_.solution (data : Witness p q G) (hp : p = 3) {e : ℕ}
    (hexp : ∀ w ∈ data.U, conjGen data * w = w ^ e * conjGen data)
    (r : normOneUnits p q) :
    layerFieldHom data 2 (Multiplicative.ofAdd (normOneVal r))
      = (layerFieldHom data 0 (Multiplicative.ofAdd (normOneVal (r ^ e))))⁻¹ *
        (layerFieldHom data 1 (Multiplicative.ofAdd (normOneVal (r ^ (e * e)))))⁻¹ := by
  have hrel := layered_relation_field data hp hexp (r ^ e)
  have h1 : (r ^ e) ^ (e * e) = r := by
    rw [← pow_mul, ← mul_assoc]
    exact normOneUnits_pow_cube data hp hexp r
  have h2 : (r ^ e) ^ e = r ^ (e * e) := by rw [← pow_mul]
  rw [h1, h2] at hrel
  have hone : layerFieldHom data 2 (Multiplicative.ofAdd (normOneVal r)) *
      (layerFieldHom data 1 (Multiplicative.ofAdd (normOneVal (r ^ (e * e)))) *
        layerFieldHom data 0 (Multiplicative.ofAdd (normOneVal (r ^ e)))) = 1 := by
    rw [← mul_assoc]
    exact hrel
  rw [eq_inv_iff_mul_eq_one.mpr hone, mul_inv_rev]
end PeterfalviProblem
