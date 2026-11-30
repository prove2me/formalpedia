-- Prove2me | solution 1 for PeterfalviProblem.ConjPair.of_collisionPair
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:56:29.863009+00:00
-- url     : https://prove2.me/submissions/fb7baebd-6add-44f0-80ab-9779208d5dfe

import Definitions.hex_08.hex_06.Def_PeterfalviProblem_Algebra_FrobeniusCyclicModule
import Definitions.hex_a8.hex_fa.Def_PeterfalviProblem_Proof_CommutingSubgroup
import Definitions.hex_18.hex_53.Def_PeterfalviProblem_Proof_PairComposition
import Theorems.hex_c1.hex_57.Thm_PeterfalviProblem_conjGen_def
import Theorems.hex_18.hex_d6.Thm_PeterfalviProblem_layerFieldHom_apply
import Theorems.hex_a4.hex_f1.Thm_PeterfalviProblem_layerFieldHom_one_conj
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
section PairComposition
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]
namespace ConjPair
variable {data : Witness p q G} {e : ℕ}
private theorem layer_neg (data : Witness p q G) (i : ℕ)
    {x y : GaloisField p q} (h : x = -y) :
    layerFieldHom data i (Multiplicative.ofAdd x)
      = (layerFieldHom data i (Multiplicative.ofAdd y))⁻¹ := by
  subst h
  rw [ofAdd_neg]
  exact map_inv _ _
end ConjPair
end PairComposition
end PeterfalviProblem
end

set_option autoImplicit false
open PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]
namespace PeterfalviProblem
namespace ConjPair
theorem _root_.solution (data : Witness p q G) (hp : p = 3) (hq : q ≠ 0)
    {e : ℕ} (hexp : ∀ w ∈ data.U, conjGen data * w = w ^ e * conjGen data)
    {S S' : GaloisField p q} (hpair : CollisionPair p q e S S') : ConjPair data e S S' := by
  obtain ⟨p₀, p₁, r₀, r₁, d₀, hpp, hrr, hcoll, hd, hS, hS'⟩ := hpair
  have hd0 : normOneVal d₀ ≠ 0 := Units.ne_zero _
  have hdcube : normOneVal d₀ ^ (e * e * e) = normOneVal d₀ := by
    have hu := normOneUnits_pow_cube data hp hexp d₀
    calc normOneVal d₀ ^ (e * e * e) = normOneVal (d₀ ^ (e * e * e)) := by rw [normOneVal_pow]
      _ = normOneVal d₀ := by rw [hu]
  have hZval : normOneVal (d₀⁻¹ ^ (e * e)) ^ (e * e) * normOneVal d₀ ^ e = 1 := by
    have hexp4 : e * e * (e * e) = e * e * e * e := by ring
    rw [normOneVal_pow, normOneVal_inv, ← pow_mul, inv_pow, hexp4, pow_mul, hdcube]
    exact inv_mul_cancel₀ (pow_ne_zero _ hd0)
  have hSd : S * normOneVal d₀ ^ e
      = normOneVal p₁ ^ (e * e) - normOneVal p₀ ^ (e * e) := by
    rw [hS, mul_assoc, hZval, mul_one]
  have hS'd : S' * normOneVal d₀ ^ e
      = normOneVal r₁ ^ (e * e) - normOneVal r₀ ^ (e * e) := by
    rw [hS', mul_assoc, hZval, mul_one]
  have hdsq : IsSquare (normOneVal d₀) := by
    have := (mem_normOneUnits_iff_isSquare hp hq (d₀ : (GaloisField p q)ˣ)).mp d₀.2
    simpa [normOneVal] using this
  intro w hw hw0
  -- normalise the argument: `w = δ · v` with `v` a non-zero square
  have hv_sq : IsSquare ((normOneVal d₀)⁻¹ * w) := hdsq.inv.mul hw
  have hv0 : (normOneVal d₀)⁻¹ * w ≠ 0 := mul_ne_zero (inv_ne_zero hd0) hw0
  obtain ⟨u0, hu0⟩ : ∃ u0 : normOneUnits p q,
      normOneVal u0 = (normOneVal d₀)⁻¹ * w :=
    ⟨⟨Units.mk0 _ hv0, (mem_normOneUnits_iff_isSquare hp hq _).mpr (by simpa using hv_sq)⟩, rfl⟩
  have hcubev : normOneVal u0 ^ (e * e * e) = normOneVal u0 := by
    have hu := normOneUnits_pow_cube data hp hexp u0
    calc normOneVal u0 ^ (e * e * e) = normOneVal (u0 ^ (e * e * e)) := by rw [normOneVal_pow]
      _ = normOneVal u0 := by rw [hu]
  have hue : normOneVal (u0 ^ (e * e)) ^ e = (normOneVal d₀)⁻¹ * w := by
    rw [normOneVal_pow, ← pow_mul, hcubev, hu0]
  have hue2 : normOneVal (u0 ^ (e * e)) ^ (e * e) = ((normOneVal d₀)⁻¹ * w) ^ e := by
    have hexp4 : e * e * (e * e) = e * e * e * e := by ring
    rw [normOneVal_pow, ← pow_mul, hexp4, pow_mul, hcubev, hu0]
  have hrel := layerFieldHom_one_conj data hp hexp p₀ p₁ r₀ r₁ (u0 ^ (e * e)) hpp hrr hcoll
  rw [hue, hue2, ← hd] at hrel
  have hw' : normOneVal d₀ * ((normOneVal d₀)⁻¹ * w) = w := by
    rw [← mul_assoc, mul_inv_cancel₀ hd0, one_mul]
  have hcancel : ∀ X : GaloisField p q,
      X * normOneVal d₀ ^ e * ((normOneVal d₀)⁻¹ * w) ^ e = X * w ^ e := by
    intro X
    rw [mul_pow, inv_pow]
    calc X * normOneVal d₀ ^ e * ((normOneVal d₀ ^ e)⁻¹ * w ^ e)
        = X * (normOneVal d₀ ^ e * (normOneVal d₀ ^ e)⁻¹) * w ^ e := by ring
      _ = X * w ^ e := by rw [mul_inv_cancel₀ (pow_ne_zero _ hd0)]; ring
  have hbS : (normOneVal p₁ ^ (e * e) - normOneVal p₀ ^ (e * e)) *
      ((normOneVal d₀)⁻¹ * w) ^ e = S * w ^ e := by
    rw [← hSd]; exact hcancel S
  have hbS' : (normOneVal r₁ ^ (e * e) - normOneVal r₀ ^ (e * e)) *
      ((normOneVal d₀)⁻¹ * w) ^ e = S' * w ^ e := by
    rw [← hS'd]; exact hcancel S'
  rw [hw', hbS, hbS'] at hrel
  rw [ConjPair.layer_neg data 0 (rfl : -w = -w)] at hrel
  exact hrel.symm
end ConjPair
end PeterfalviProblem
