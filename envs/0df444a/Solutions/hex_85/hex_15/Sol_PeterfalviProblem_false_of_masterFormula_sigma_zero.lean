-- Prove2me | solution 1 for PeterfalviProblem.false_of_masterFormula_sigma_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T08:27:58.562054+00:00
-- url     : https://prove2.me/submissions/a6f29427-3f76-404c-a34f-de14242c176e

import Definitions.hex_21.hex_be.Def_PeterfalviProblem_Proof_Exponent
import Definitions.hex_7c.hex_af.Def_PeterfalviProblem_Proof_FrobeniusPower
import Definitions.hex_89.hex_58.Def_PeterfalviProblem_Proof_MasterFormula
import Definitions.hex_27.hex_16.Def_PeterfalviProblem_Proof_Endgame
import Theorems.hex_9a.hex_e0.Thm_PeterfalviProblem_Paley_exists_paley_collision_pow_mul_down
import Theorems.hex_db.hex_52.Thm_PeterfalviProblem_Paley_pow_injective_of_cube
import Theorems.hex_c1.hex_57.Thm_PeterfalviProblem_conjGen_def
import Theorems.hex_8d.hex_d6.Thm_PeterfalviProblem_exists_collisionPair_of_sub_ne_zero
import Theorems.hex_4f.hex_25.Thm_PeterfalviProblem_false_of_collisionPair
import Theorems.hex_ae.hex_f6.Thm_PeterfalviProblem_isSquare_or_isSquare_neg_galois
import Theorems.hex_18.hex_d6.Thm_PeterfalviProblem_layerFieldHom_apply
import Theorems.hex_82.hex_68.Thm_PeterfalviProblem_legWeight_false
import Theorems.hex_01.hex_08.Thm_PeterfalviProblem_legWeight_true
import Theorems.hex_32.hex_03.Thm_PeterfalviProblem_mem_normOneUnits_iff_isSquare
import Theorems.hex_04.hex_a8.Thm_PeterfalviProblem_normOneMulAction_apply
import Theorems.hex_9b.hex_38.Thm_PeterfalviProblem_normOneVal_inv
import Theorems.hex_a7.hex_0f.Thm_PeterfalviProblem_normOneVal_mul
import Theorems.hex_3e.hex_a6.Thm_PeterfalviProblem_normOneVal_pow
import Theorems.hex_8a.hex_65.Thm_PeterfalviProblem_not_isSquare_neg_one_galois
import Theorems.hex_4c.hex_aa.Thm_PeterfalviProblem_not_isSquare_of_isSquare_neg
import Theorems.hex_db.hex_8c.Thm_PeterfalviProblem_skewPair_edge_left_ne_zero
import Theorems.hex_71.hex_b5.Thm_PeterfalviProblem_sqSelect_of_isSquare
import Theorems.hex_91.hex_f5.Thm_PeterfalviProblem_sqSelect_of_not_isSquare
attribute [local simp] PeterfalviProblem.conjGen_def
attribute [local simp] PeterfalviProblem.layerFieldHom_apply
attribute [local simp] PeterfalviProblem.legWeight_false
attribute [local simp] PeterfalviProblem.legWeight_true
attribute [local simp] PeterfalviProblem.normOneMulAction_apply
attribute [local simp] PeterfalviProblem.normOneVal_inv
attribute [local simp] PeterfalviProblem.normOneVal_mul
attribute [local simp] PeterfalviProblem.normOneVal_pow


section
namespace PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]
private theorem sqSelect_neg_apply (hneg1 : ¬IsSquare (-1 : GaloisField p q))
    {x : GaloisField p q} (hdich : IsSquare x ∨ IsSquare (-x)) (hx0 : x ≠ 0)
    {lam : GaloisField p q} :
    sqSelect (-x) lam (-lam) = -sqSelect x lam (-lam) := by
  by_cases hx : IsSquare x
  · have hnx : ¬IsSquare (-x) :=
      not_isSquare_of_isSquare_neg hneg1 (neg_ne_zero.mpr hx0) (by rwa [neg_neg])
    rw [sqSelect_of_not_isSquare hnx, sqSelect_of_isSquare hx]
  · have hnegx : IsSquare (-x) := hdich.resolve_left hx
    rw [sqSelect_of_isSquare hnegx, sqSelect_of_not_isSquare hx, neg_neg]
end PeterfalviProblem
end

set_option autoImplicit false
open PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]
namespace PeterfalviProblem
theorem _root_.solution (data : Witness p q G) (hp : p = 3)
    (hqprime : q.Prime) (hq3 : q ≠ 3) (hqodd : Odd q) {e : ℕ} (he : Odd e)
    (hcube : ∀ z : GaloisField p q, z ^ (e * e * e) = z)
    (hexp : ∀ w ∈ data.U, conjGen data * w = w ^ e * conjGen data)
    {a₀ a₁ b₀ b₁ : normOneUnits p q}
    (haa : normOneVal a₀ = normOneVal a₁ + 1) (hbb : normOneVal b₀ = normOneVal b₁ + 1)
    (hab : normOneVal a₀ ≠ normOneVal b₀)
    {lam : GaloisField p q} (hmaster : MasterFormula e lam (-lam)) : False := by
  subst hp
  have hq0 : q ≠ 0 := hqprime.ne_zero
  have hneg1 := not_isSquare_neg_one_galois rfl hq0 hqodd
  -- `K` is constant: `K(x) = K(y)` for every ordered pair
  have key : ∀ x₀ x₁ y₀ y₁ : normOneUnits 3 q,
      normOneVal x₀ = normOneVal x₁ + 1 → normOneVal y₀ = normOneVal y₁ + 1 →
      normOneVal x₀ ≠ normOneVal y₀ →
      normOneVal x₁ ^ (e * e) - normOneVal x₀ ^ (e * e)
        = normOneVal y₁ ^ (e * e) - normOneVal y₀ ^ (e * e) := by
    intro x₀ x₁ y₀ y₁ hxx hyy hxy
    have hd0 : normOneVal y₀ ^ e - normOneVal x₀ ^ e ≠ 0 :=
      skewPair_edge_left_ne_zero hcube hxy
    have hne₁ : normOneVal x₁ ≠ normOneVal y₁ :=
      fun h => hxy (by linear_combination hxx - hyy + h)
    have hd1 : normOneVal y₁ ^ e - normOneVal x₁ ^ e ≠ 0 :=
      skewPair_edge_left_ne_zero hcube hne₁
    have h1 := hmaster x₀ x₁ y₀ y₁ hxx hyy hxy
    have h2 := hmaster y₀ y₁ x₀ x₁ hyy hxx hxy.symm
    rw [show normOneVal x₀ ^ e - normOneVal y₀ ^ e
        = -(normOneVal y₀ ^ e - normOneVal x₀ ^ e) by ring,
      show normOneVal x₁ ^ e - normOneVal y₁ ^ e
        = -(normOneVal y₁ ^ e - normOneVal x₁ ^ e) by ring,
      sqSelect_neg_apply hneg1 (isSquare_or_isSquare_neg_galois rfl hq0 hqodd hd0) hd0,
      sqSelect_neg_apply hneg1 (isSquare_or_isSquare_neg_galois rfl hq0 hqodd hd1) hd1,
      he.neg_pow, he.neg_pow] at h2
    linear_combination h1 - h2
  -- translate to a `powDiff (e²)`-collision on the Paley set
  let : Fintype (GaloisField 3 q) := Fintype.ofFinite _
  have : CharP (GaloisField 3 q) 3 := by
    rw [← Algebra.charP_iff (ZMod 3) (GaloisField 3 q) 3]
    exact ZMod.charP 3
  have hchar2 : ringChar (GaloisField 3 q) ≠ 2 := by
    rw [ringChar.eq (GaloisField 3 q) 3]
    norm_num
  have h4 : Fintype.card (GaloisField 3 q) % 4 = 3 := by
    rw [show Fintype.card (GaloisField 3 q) = 3 ^ q by
      rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 3 q hq0]
    have hq2 : q % 2 = 1 := Nat.odd_iff.mp hqodd
    have hk : q = 2 * (q / 2) + 1 := by omega
    rw [hk, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
    norm_num
  have hmem : ∀ x₀ x₁ : normOneUnits 3 q,
      normOneVal x₀ = normOneVal x₁ + 1 →
      normOneVal x₁ ∈ Paley.paleySet (GaloisField 3 q) := by
    intro x₀ x₁ hxx
    refine ⟨Units.ne_zero _, ?_, ?_, ?_⟩
    · have := (mem_normOneUnits_iff_isSquare rfl hq0 (x₁ : (GaloisField 3 q)ˣ)).mp x₁.2
      simpa [normOneVal] using this
    · rw [← hxx]
      exact Units.ne_zero _
    · rw [← hxx]
      have := (mem_normOneUnits_iff_isSquare rfl hq0 (x₀ : (GaloisField 3 q)ˣ)).mp x₀.2
      simpa [normOneVal] using this
  have hne₁ : normOneVal a₁ ≠ normOneVal b₁ :=
    fun h => hab (by linear_combination haa - hbb + h)
  have hval : Paley.powDiff (e * e) (normOneVal a₁) = Paley.powDiff (e * e) (normOneVal b₁) := by
    have hKab := key a₀ a₁ b₀ b₁ haa hbb hab
    rw [Paley.powDiff, Paley.powDiff, ← haa, ← hbb]
    linear_combination -hKab
  obtain ⟨c, hcP, d, hdP, hcd, hpd⟩ := Paley.exists_paley_collision_pow_mul_down hchar2 h4
    he hcube (hmem a₀ a₁ haa) (hmem b₀ b₁ hbb) hne₁ hval
  -- package the `e`-collision as a `CollisionPair`; `false_of_collisionPair` refutes it
  obtain ⟨hc0, hcsq, hc10, hc1sq⟩ := hcP
  obtain ⟨hd0, hdsq, hd10, hd1sq⟩ := hdP
  have hcoll : ∃ S S', CollisionPair 3 q e S S' := by
    refine exists_collisionPair_of_sub_ne_zero rfl hq0 hqodd
      ⟨Units.mk0 (c + 1) hc10, (mem_normOneUnits_iff_isSquare rfl hq0 _).mpr
        (by simpa using hc1sq)⟩
      ⟨Units.mk0 c hc0, (mem_normOneUnits_iff_isSquare rfl hq0 _).mpr (by simpa using hcsq)⟩
      ⟨Units.mk0 (d + 1) hd10, (mem_normOneUnits_iff_isSquare rfl hq0 _).mpr
        (by simpa using hd1sq)⟩
      ⟨Units.mk0 d hd0, (mem_normOneUnits_iff_isSquare rfl hq0 _).mpr (by simpa using hdsq)⟩
      rfl rfl ?_ ?_
    · have := hpd
      rw [Paley.powDiff, Paley.powDiff] at this
      exact this
    · intro h0
      have hd1c1 : (d + 1 : GaloisField 3 q) ^ e = (c + 1) ^ e := by
        have : normOneVal (⟨Units.mk0 (d + 1) hd10, _⟩ : normOneUnits 3 q) ^ e
            - normOneVal (⟨Units.mk0 (c + 1) hc10, _⟩ : normOneUnits 3 q) ^ e = 0 := h0
        simpa [normOneVal, sub_eq_zero] using this
      exact hcd (by linear_combination (Paley.pow_injective_of_cube hcube hd1c1).symm)
  obtain ⟨S, S', hpair⟩ := hcoll
  exact false_of_collisionPair data rfl hqprime hq3 hqodd he hcube hexp hpair
end PeterfalviProblem
