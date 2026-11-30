-- Prove2me | solution 1 for PeterfalviProblem.skewPair_edge
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:53:24.41784+00:00
-- url     : https://prove2.me/submissions/2aa447ed-f10d-417b-8db7-35ae820bfe9f

import Definitions.hex_18.hex_53.Def_PeterfalviProblem_Proof_PairComposition
import Definitions.hex_11.hex_5d.Def_PeterfalviProblem_Proof_SkewCalculus
import Theorems.hex_c1.hex_57.Thm_PeterfalviProblem_conjGen_def
import Theorems.hex_18.hex_d6.Thm_PeterfalviProblem_layerFieldHom_apply
import Theorems.hex_2f.hex_e4.Thm_PeterfalviProblem_layerFieldHom_two_factor
import Theorems.hex_32.hex_03.Thm_PeterfalviProblem_mem_normOneUnits_iff_isSquare
import Theorems.hex_04.hex_a8.Thm_PeterfalviProblem_normOneMulAction_apply
import Theorems.hex_8a.hex_0d.Thm_PeterfalviProblem_normOneUnits_pow_cube
import Theorems.hex_9b.hex_38.Thm_PeterfalviProblem_normOneVal_inv
import Theorems.hex_a7.hex_0f.Thm_PeterfalviProblem_normOneVal_mul
import Theorems.hex_3e.hex_a6.Thm_PeterfalviProblem_normOneVal_pow
attribute [local simp] PeterfalviProblem.conjGen_def
attribute [local simp] PeterfalviProblem.layerFieldHom_apply
attribute [local simp] PeterfalviProblem.normOneMulAction_apply
attribute [local simp] PeterfalviProblem.normOneVal_inv
attribute [local simp] PeterfalviProblem.normOneVal_mul
attribute [local simp] PeterfalviProblem.normOneVal_pow


section
namespace PeterfalviProblem
section SkewCalculus
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]
private theorem layer_split (data : Witness p q G) (i : ℕ)
    {x y z : GaloisField p q} (h : x = y + z) :
    layerFieldHom data i (Multiplicative.ofAdd x)
      = layerFieldHom data i (Multiplicative.ofAdd y) *
        layerFieldHom data i (Multiplicative.ofAdd z) := by
  subst h
  rw [ofAdd_add]
  exact map_mul _ _ _
private theorem layer_neg (data : Witness p q G) (i : ℕ)
    {x y : GaloisField p q} (h : x = -y) :
    layerFieldHom data i (Multiplicative.ofAdd x)
      = (layerFieldHom data i (Multiplicative.ofAdd y))⁻¹ := by
  subst h
  rw [ofAdd_neg]
  exact map_inv _ _
namespace SkewPair
variable {data : Witness p q G} {e : ℕ}
end SkewPair
namespace FrobFam
variable {data : Witness p q G} {e : ℕ}
end FrobFam
end SkewCalculus
end PeterfalviProblem
end

set_option autoImplicit false
open PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]
namespace PeterfalviProblem
theorem _root_.solution (data : Witness p q G) (hp : p = 3) (hq : q ≠ 0) {e : ℕ}
    (hexp : ∀ w ∈ data.U, conjGen data * w = w ^ e * conjGen data)
    (p₀ p₁ r₀ r₁ : normOneUnits p q)
    (hpp : normOneVal p₀ = normOneVal p₁ + 1) (hrr : normOneVal r₀ = normOneVal r₁ + 1) :
    SkewPair data e (normOneVal r₀ ^ e - normOneVal p₀ ^ e)
      (normOneVal r₁ ^ e - normOneVal p₁ ^ e)
      (normOneVal p₁ ^ (e * e) - normOneVal p₀ ^ (e * e))
      (normOneVal r₁ ^ (e * e) - normOneVal r₀ ^ (e * e)) := by
  intro w hw hw0
  obtain ⟨u, hu⟩ : ∃ u : normOneUnits p q, normOneVal u = w :=
    ⟨⟨Units.mk0 w hw0, (mem_normOneUnits_iff_isSquare hp hq _).mpr (by simpa using hw)⟩, rfl⟩
  -- the auxiliary height `z := u^{e²}` satisfies `zᵉ = u` and `z^{e²} = uᵉ`
  have hz1 : (u ^ (e * e)) ^ e = u := by
    rw [← pow_mul]
    exact normOneUnits_pow_cube data hp hexp u
  have hz2 : (u ^ (e * e)) ^ (e * e) = u ^ e := by
    rw [← pow_mul, show e * e * (e * e) = e * e * e * e by ring, pow_mul,
      normOneUnits_pow_cube data hp hexp u]
  have hP := layerFieldHom_two_factor data hp hexp p₀ p₁ (u ^ (e * e)) hpp
  have hR := layerFieldHom_two_factor data hp hexp r₀ r₁ (u ^ (e * e)) hrr
  rw [hz1, hz2] at hP hR
  simp only [normOneVal_mul, normOneVal_pow, hu] at hP hR
  have hEq := hP.symm.trans hR
  rw [layer_split data 0 (show (normOneVal r₀ ^ e - normOneVal p₀ ^ e) * w
        = normOneVal r₀ ^ e * w + -(normOneVal p₀ ^ e * w) by ring),
    layer_neg data 0 (rfl : -(normOneVal p₀ ^ e * w) = -(normOneVal p₀ ^ e * w)),
    layer_split data 0 (show (normOneVal r₁ ^ e - normOneVal p₁ ^ e) * w
        = normOneVal r₁ ^ e * w + -(normOneVal p₁ ^ e * w) by ring),
    layer_neg data 0 (rfl : -(normOneVal p₁ ^ e * w) = -(normOneVal p₁ ^ e * w))]
  calc layerFieldHom data 0 (Multiplicative.ofAdd (normOneVal r₀ ^ e * w)) *
        (layerFieldHom data 0 (Multiplicative.ofAdd (normOneVal p₀ ^ e * w)))⁻¹ *
        layerFieldHom data 1 (Multiplicative.ofAdd
          ((normOneVal p₁ ^ (e * e) - normOneVal p₀ ^ (e * e)) * w ^ e)) *
        (layerFieldHom data 0 (Multiplicative.ofAdd (normOneVal r₁ ^ e * w)) *
          (layerFieldHom data 0 (Multiplicative.ofAdd (normOneVal p₁ ^ e * w)))⁻¹)⁻¹
      = layerFieldHom data 0 (Multiplicative.ofAdd (normOneVal r₀ ^ e * w)) *
          ((layerFieldHom data 0 (Multiplicative.ofAdd (normOneVal p₀ ^ e * w)))⁻¹ *
            layerFieldHom data 1 (Multiplicative.ofAdd
              ((normOneVal p₁ ^ (e * e) - normOneVal p₀ ^ (e * e)) * w ^ e)) *
            layerFieldHom data 0 (Multiplicative.ofAdd (normOneVal p₁ ^ e * w))) *
          (layerFieldHom data 0 (Multiplicative.ofAdd (normOneVal r₁ ^ e * w)))⁻¹ := by
        group
    _ = layerFieldHom data 0 (Multiplicative.ofAdd (normOneVal r₀ ^ e * w)) *
          ((layerFieldHom data 0 (Multiplicative.ofAdd (normOneVal r₀ ^ e * w)))⁻¹ *
            layerFieldHom data 1 (Multiplicative.ofAdd
              ((normOneVal r₁ ^ (e * e) - normOneVal r₀ ^ (e * e)) * w ^ e)) *
            layerFieldHom data 0 (Multiplicative.ofAdd (normOneVal r₁ ^ e * w))) *
          (layerFieldHom data 0 (Multiplicative.ofAdd (normOneVal r₁ ^ e * w)))⁻¹ := by
        rw [hEq]
    _ = layerFieldHom data 1 (Multiplicative.ofAdd
          ((normOneVal r₁ ^ (e * e) - normOneVal r₀ ^ (e * e)) * w ^ e)) := by
        group
end PeterfalviProblem
