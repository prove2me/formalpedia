-- Prove2me | solution 1 for GMRDiversity.lemma_1_coset
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T02:07:03.87746+00:00
-- url     : https://prove2.me/submissions/f8df52fa-31cb-4e3e-96d0-6f18da0485a5

import Mathlib
import Definitions.hex_8e.hex_be.Def_ExtremalForrelation_Nonadaptive_Basic

section
namespace GMRDiversity.Dev.Alg
open ExtremalForrelation.Nonadaptive

theorem natCard_eq_pow {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] [Finite M] :
    Nat.card M = 2 ^ Module.finrank (ZMod 2) M := by
  haveI := Fintype.ofFinite M
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 2)]
  simp [ZMod.card]

end GMRDiversity.Dev.Alg
end

section
namespace GMRDiversity
open ExtremalForrelation.Nonadaptive GMRDiversity.Dev.Alg

theorem chk_lemma_1_coset {n : ℕ} (S : Submodule (ZMod 2) (V n)) (x : V n) (hx : x ∉ S) :
    (∀ a : V n, x ∈ S ⊔ Submodule.span (ZMod 2) {a} ↔ a - x ∈ S) ∧
    (PMF.uniformOfFintype (V n)).toOuterMeasure {a | x ∈ S ⊔ Submodule.span (ZMod 2) {a}}
      = (Nat.card S : ENNReal) / 2 ^ n ∧
    Nat.card S = 2 ^ Module.finrank (ZMod 2) S ∧
    (∀ w j : ℕ, Module.finrank (ZMod 2) S ≤ min w (j - 1) →
      (PMF.uniformOfFintype (V n)).toOuterMeasure {a | x ∈ S ⊔ Submodule.span (ZMod 2) {a}}
        ≤ (2 : ENNReal) ^ min w (j - 1) / 2 ^ n) := by
  have h1 : ∀ a : V n, x ∈ S ⊔ Submodule.span (ZMod 2) {a} ↔ a - x ∈ S := by
    intro a
    constructor
    · intro h
      obtain ⟨s, hs, z, hz, hsz⟩ := Submodule.mem_sup.mp h
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
      have : c = 0 ∨ c = 1 := by
        clear h hsz hz hs hx
        revert c; decide
      rcases this with rfl | rfl
      · exfalso; apply hx; rw [← hsz]; simpa using hs
      · have : a - x = -s := by rw [← hsz]; simp
        rw [this]; exact S.neg_mem hs
    · intro h
      have : x = -(a - x) + (1 : ZMod 2) • a := by simp
      rw [this]
      exact Submodule.add_mem_sup (S.neg_mem h)
        (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self a))
  have h3 : Nat.card S = 2 ^ Module.finrank (ZMod 2) S := natCard_eq_pow
  have h2 : (PMF.uniformOfFintype (V n)).toOuterMeasure {a | x ∈ S ⊔ Submodule.span (ZMod 2) {a}}
      = (Nat.card S : ENNReal) / 2 ^ n := by
    have hset : {a | x ∈ S ⊔ Submodule.span (ZMod 2) {a}} = {a | a - x ∈ S} := by
      ext a; exact h1 a
    rw [hset]
    haveI := Fintype.ofFinite S
    haveI : Fintype {a : V n | a - x ∈ S} := Fintype.ofFinite _
    rw [PMF.toOuterMeasure_uniformOfFintype_apply]
    have : Fintype.card {a : V n | a - x ∈ S} = Nat.card S := by
      rw [← Nat.card_eq_fintype_card]
      exact Nat.card_congr
        { toFun := fun a => ⟨a.1 - x, a.2⟩
          invFun := fun t => ⟨t.1 + x, by simp⟩
          left_inv := fun a => by ext; simp
          right_inv := fun t => by ext; simp }
    rw [this]
    simp [Fintype.card_fun, ZMod.card]
  refine ⟨h1, h2, h3, ?_⟩
  intro w j hle
  rw [h2, h3]
  apply ENNReal.div_le_div_right
  push_cast
  exact pow_le_pow_right₀ (by norm_num) hle

end GMRDiversity
end

theorem solution : type_of% @GMRDiversity.chk_lemma_1_coset := @GMRDiversity.chk_lemma_1_coset
