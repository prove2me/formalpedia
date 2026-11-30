-- Prove2me | solution 1 for PeterfalviProblem.false_of_masterFormula_delta_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:51:23.153185+00:00
-- url     : https://prove2.me/submissions/e42f187e-d9a7-4989-9a28-22ef7734d02b

import Definitions.hex_21.hex_be.Def_PeterfalviProblem_Proof_Exponent
import Definitions.hex_7c.hex_af.Def_PeterfalviProblem_Proof_FrobeniusPower
import Definitions.hex_89.hex_58.Def_PeterfalviProblem_Proof_MasterFormula
import Definitions.hex_27.hex_16.Def_PeterfalviProblem_Proof_Endgame
import Theorems.hex_84.hex_c4.Thm_PeterfalviProblem_sqSelect_self
import Theorems.hex_c1.hex_57.Thm_PeterfalviProblem_conjGen_def
import Theorems.hex_18.hex_d6.Thm_PeterfalviProblem_layerFieldHom_apply
import Theorems.hex_82.hex_68.Thm_PeterfalviProblem_legWeight_false
import Theorems.hex_01.hex_08.Thm_PeterfalviProblem_legWeight_true
import Theorems.hex_04.hex_a8.Thm_PeterfalviProblem_normOneMulAction_apply
import Theorems.hex_9b.hex_38.Thm_PeterfalviProblem_normOneVal_inv
import Theorems.hex_a7.hex_0f.Thm_PeterfalviProblem_normOneVal_mul
import Theorems.hex_3e.hex_a6.Thm_PeterfalviProblem_normOneVal_pow
import Theorems.hex_1c.hex_5f.Thm_PeterfalviProblem_skewPair_edge_weight_ne_zero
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
private theorem false_of_antisym_triple (hp : p = 3) {Ka Kb Kc : GaloisField p q}
    (hab : Ka + Kb = 0) (hac : Ka + Kc = 0) (hbc : Kb + Kc = 0) (hc : Kc ≠ 0) : False := by
  subst hp
  have h30 : (3 : GaloisField 3 q) = 0 := by
    exact_mod_cast CharP.cast_eq_zero (GaloisField 3 q) 3
  have h2 : (2 : GaloisField 3 q) * Kc = 0 := by linear_combination hac + hbc - hab
  have h2ne : (2 : GaloisField 3 q) ≠ 0 := fun h20 =>
    one_ne_zero (by linear_combination h30 - h20 : (1 : GaloisField 3 q) = 0)
  exact hc ((mul_eq_zero.mp h2).resolve_left h2ne)
end PeterfalviProblem
end

set_option autoImplicit false
open PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]
namespace PeterfalviProblem
theorem _root_.solution (hp : p = 3) {e : ℕ} (he : Odd e)
    (hcube : ∀ z : GaloisField p q, z ^ (e * e * e) = z)
    {a₀ a₁ b₀ b₁ c₀ c₁ : normOneUnits p q}
    (haa : normOneVal a₀ = normOneVal a₁ + 1) (hbb : normOneVal b₀ = normOneVal b₁ + 1)
    (hcc : normOneVal c₀ = normOneVal c₁ + 1)
    (hab : normOneVal a₀ ≠ normOneVal b₀) (hac : normOneVal a₀ ≠ normOneVal c₀)
    (hbc : normOneVal b₀ ≠ normOneVal c₀)
    {lam : GaloisField p q} (hmaster : MasterFormula e lam lam) : False := by
  have key : ∀ x₀ x₁ y₀ y₁ : normOneUnits p q,
      normOneVal x₀ = normOneVal x₁ + 1 → normOneVal y₀ = normOneVal y₁ + 1 →
      normOneVal x₀ ≠ normOneVal y₀ →
      (normOneVal x₁ ^ (e * e) - normOneVal x₀ ^ (e * e))
        + (normOneVal y₁ ^ (e * e) - normOneVal y₀ ^ (e * e)) = 0 := by
    intro x₀ x₁ y₀ y₁ hxx hyy hxy
    have h1 := hmaster x₀ x₁ y₀ y₁ hxx hyy hxy
    have h2 := hmaster y₀ y₁ x₀ x₁ hyy hxx hxy.symm
    simp only [sqSelect_self] at h1 h2
    have hnp₀ : (normOneVal x₀ ^ e - normOneVal y₀ ^ e) ^ e
        = -(normOneVal y₀ ^ e - normOneVal x₀ ^ e) ^ e := by
      rw [show normOneVal x₀ ^ e - normOneVal y₀ ^ e
          = -(normOneVal y₀ ^ e - normOneVal x₀ ^ e) by ring, he.neg_pow]
    have hnp₁ : (normOneVal x₁ ^ e - normOneVal y₁ ^ e) ^ e
        = -(normOneVal y₁ ^ e - normOneVal x₁ ^ e) ^ e := by
      rw [show normOneVal x₁ ^ e - normOneVal y₁ ^ e
          = -(normOneVal y₁ ^ e - normOneVal x₁ ^ e) by ring, he.neg_pow]
    linear_combination h1 + h2 + lam * hnp₀ - lam * hnp₁
  exact false_of_antisym_triple hp (key a₀ a₁ b₀ b₁ haa hbb hab)
    (key a₀ a₁ c₀ c₁ haa hcc hac) (key b₀ b₁ c₀ c₁ hbb hcc hbc)
    (skewPair_edge_weight_ne_zero hcube hcc)
end PeterfalviProblem
