-- Prove2me | solution 1 for PeterfalviProblem.CollisionPair.frobenius
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:48:30.485097+00:00
-- url     : https://prove2.me/submissions/691e1aa1-3503-4d21-88eb-60c65a6db142

import Definitions.hex_08.hex_06.Def_PeterfalviProblem_Algebra_FrobeniusCyclicModule
import Definitions.hex_a8.hex_fa.Def_PeterfalviProblem_Proof_CommutingSubgroup
import Definitions.hex_18.hex_53.Def_PeterfalviProblem_Proof_PairComposition
import Theorems.hex_c1.hex_57.Thm_PeterfalviProblem_conjGen_def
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
namespace CollisionPair
theorem _root_.solution {e : ℕ} {S S' : GaloisField p q}
    (h : CollisionPair p q e S S') : CollisionPair p q e (S ^ p) (S' ^ p) := by
  obtain ⟨p₀, p₁, r₀, r₁, d₀, hpp, hrr, hcoll, hd, rfl, rfl⟩ := h
  have hswap : ∀ (a : GaloisField p q) (k : ℕ), (a ^ p) ^ k = (a ^ k) ^ p := by
    intro a k
    rw [← pow_mul, Nat.mul_comm, pow_mul]
  have hd0 : ((d₀ ^ p)⁻¹ : normOneUnits p q) ^ (e * e) = (d₀⁻¹ ^ (e * e)) ^ p := by
    rw [← inv_pow, ← pow_mul, ← pow_mul, Nat.mul_comm p (e * e)]
  refine ⟨p₀ ^ p, p₁ ^ p, r₀ ^ p, r₁ ^ p, d₀ ^ p, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [normOneVal_pow]
    rw [hpp, add_pow_char, one_pow]
  · simp only [normOneVal_pow]
    rw [hrr, add_pow_char, one_pow]
  · simp only [normOneVal_pow, hswap, ← sub_pow_char, hcoll]
  · simp only [normOneVal_pow, hswap, ← sub_pow_char]
    rw [hd]
  · rw [hd0]
    simp only [normOneVal_pow, hswap, ← sub_pow_char, ← mul_pow]
  · rw [hd0]
    simp only [normOneVal_pow, hswap, ← sub_pow_char, ← mul_pow]
end CollisionPair
end PeterfalviProblem
