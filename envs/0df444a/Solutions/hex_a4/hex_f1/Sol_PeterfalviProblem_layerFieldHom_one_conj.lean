-- Prove2me | solution 1 for PeterfalviProblem.layerFieldHom_one_conj
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:53:23.406017+00:00
-- url     : https://prove2.me/submissions/84f3f401-971e-4855-a62a-1696cbb5c378

import Definitions.hex_8c.hex_97.Def_PeterfalviProblem_Proof_CubeRelation
import Definitions.hex_11.hex_00.Def_PeterfalviProblem_Proof_FieldLayers
import Theorems.hex_a7.hex_0f.Thm_PeterfalviProblem_normOneVal_mul
import Theorems.hex_9b.hex_38.Thm_PeterfalviProblem_normOneVal_inv
import Theorems.hex_3e.hex_a6.Thm_PeterfalviProblem_normOneVal_pow
import Theorems.hex_18.hex_d6.Thm_PeterfalviProblem_layerFieldHom_apply
import Theorems.hex_2f.hex_e4.Thm_PeterfalviProblem_layerFieldHom_two_factor
import Theorems.hex_c1.hex_57.Thm_PeterfalviProblem_conjGen_def
import Theorems.hex_04.hex_a8.Thm_PeterfalviProblem_normOneMulAction_apply
attribute [local simp] PeterfalviProblem.conjGen_def
attribute [local simp] PeterfalviProblem.normOneMulAction_apply


attribute [local simp] PeterfalviProblem.normOneVal_mul
attribute [local simp] PeterfalviProblem.normOneVal_inv
attribute [local simp] PeterfalviProblem.normOneVal_pow
attribute [local simp] PeterfalviProblem.layerFieldHom_apply

set_option autoImplicit false
open PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]
namespace PeterfalviProblem
theorem _root_.solution (data : Witness p q G) (hp : p = 3) {e : ℕ}
    (hexp : ∀ w ∈ data.U, conjGen data * w = w ^ e * conjGen data)
    (p₀ p₁ r₀ r₁ z : normOneUnits p q)
    (hpp : normOneVal p₀ = normOneVal p₁ + 1) (hrr : normOneVal r₀ = normOneVal r₁ + 1)
    (hcoll : normOneVal p₀ ^ e - normOneVal p₁ ^ e = normOneVal r₀ ^ e - normOneVal r₁ ^ e) :
    layerFieldHom data 1 (Multiplicative.ofAdd
        ((normOneVal r₁ ^ (e * e) - normOneVal r₀ ^ (e * e)) * normOneVal z ^ (e * e)))
      = layerFieldHom data 0 (Multiplicative.ofAdd
            ((normOneVal r₀ ^ e - normOneVal p₀ ^ e) * normOneVal z ^ e)) *
        layerFieldHom data 1 (Multiplicative.ofAdd
            ((normOneVal p₁ ^ (e * e) - normOneVal p₀ ^ (e * e)) * normOneVal z ^ (e * e))) *
        layerFieldHom data 0 (Multiplicative.ofAdd
            (-((normOneVal r₀ ^ e - normOneVal p₀ ^ e) * normOneVal z ^ e))) := by
  have hP := layerFieldHom_two_factor data hp hexp p₀ p₁ z hpp
  have hR := layerFieldHom_two_factor data hp hexp r₀ r₁ z hrr
  rw [hP] at hR
  simp only [normOneVal_mul, normOneVal_pow] at hR
  -- solve for the second-layer factor of `r`
  have hsolve : layerFieldHom data 1 (Multiplicative.ofAdd
        ((normOneVal r₁ ^ (e * e) - normOneVal r₀ ^ (e * e)) * normOneVal z ^ (e * e)))
      = layerFieldHom data 0 (Multiplicative.ofAdd (normOneVal r₀ ^ e * normOneVal z ^ e)) *
        ((layerFieldHom data 0 (Multiplicative.ofAdd
              (normOneVal p₀ ^ e * normOneVal z ^ e)))⁻¹ *
          layerFieldHom data 1 (Multiplicative.ofAdd
              ((normOneVal p₁ ^ (e * e) - normOneVal p₀ ^ (e * e)) * normOneVal z ^ (e * e))) *
          layerFieldHom data 0 (Multiplicative.ofAdd (normOneVal p₁ ^ e * normOneVal z ^ e))) *
        (layerFieldHom data 0 (Multiplicative.ofAdd (normOneVal r₁ ^ e * normOneVal z ^ e)))⁻¹ := by
    rw [hR]
    simp only [mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one]
  -- the two first-layer differences are `δ z^e` and `-δ z^e`
  have hleft : layerFieldHom data 0 (Multiplicative.ofAdd (normOneVal r₀ ^ e * normOneVal z ^ e)) *
      (layerFieldHom data 0 (Multiplicative.ofAdd (normOneVal p₀ ^ e * normOneVal z ^ e)))⁻¹
      = layerFieldHom data 0 (Multiplicative.ofAdd
          ((normOneVal r₀ ^ e - normOneVal p₀ ^ e) * normOneVal z ^ e)) := by
    rw [← map_inv, ← map_mul, ← ofAdd_neg, ← ofAdd_add]
    congr 2
    ring
  have hright : layerFieldHom data 0 (Multiplicative.ofAdd (normOneVal p₁ ^ e * normOneVal z ^ e)) *
      (layerFieldHom data 0 (Multiplicative.ofAdd (normOneVal r₁ ^ e * normOneVal z ^ e)))⁻¹
      = layerFieldHom data 0 (Multiplicative.ofAdd
          (-((normOneVal r₀ ^ e - normOneVal p₀ ^ e) * normOneVal z ^ e))) := by
    rw [← map_inv, ← map_mul, ← ofAdd_neg, ← ofAdd_add]
    congr 2
    linear_combination (-(normOneVal z ^ e)) * hcoll
  rw [hsolve, ← hleft, ← hright]
  simp only [mul_assoc]
end PeterfalviProblem
