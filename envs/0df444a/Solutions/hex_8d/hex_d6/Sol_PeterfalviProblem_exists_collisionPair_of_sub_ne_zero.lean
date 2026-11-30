-- Prove2me | solution 1 for PeterfalviProblem.exists_collisionPair_of_sub_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:47:33.961979+00:00
-- url     : https://prove2.me/submissions/8ef3de92-e329-4e7f-b48d-288ada1601b6

import Definitions.hex_08.hex_06.Def_PeterfalviProblem_Algebra_FrobeniusCyclicModule
import Definitions.hex_a8.hex_fa.Def_PeterfalviProblem_Proof_CommutingSubgroup
import Definitions.hex_18.hex_53.Def_PeterfalviProblem_Proof_PairComposition
import Theorems.hex_ae.hex_f6.Thm_PeterfalviProblem_isSquare_or_isSquare_neg_galois
import Theorems.hex_32.hex_03.Thm_PeterfalviProblem_mem_normOneUnits_iff_isSquare


set_option autoImplicit false
open PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]
namespace PeterfalviProblem
theorem _root_.solution (hp : p = 3) (hq : q ≠ 0) (hqodd : Odd q) {e : ℕ}
    (p₀ p₁ r₀ r₁ : normOneUnits p q)
    (hpp : normOneVal p₀ = normOneVal p₁ + 1) (hrr : normOneVal r₀ = normOneVal r₁ + 1)
    (hcoll : normOneVal p₀ ^ e - normOneVal p₁ ^ e = normOneVal r₀ ^ e - normOneVal r₁ ^ e)
    (hd : normOneVal r₀ ^ e - normOneVal p₀ ^ e ≠ 0) :
    ∃ S S', CollisionPair p q e S S' := by
  subst hp
  rcases isSquare_or_isSquare_neg_galois rfl hq hqodd hd with hsq | hnsq
  · -- the given order already has a square difference
    refine ⟨_, _, p₀, p₁, r₀, r₁,
      ⟨Units.mk0 _ hd, (mem_normOneUnits_iff_isSquare rfl hq _).mpr hsq⟩,
      hpp, hrr, hcoll, rfl, rfl, rfl⟩
  · -- swap the two points; the difference changes sign
    have hd' : normOneVal p₀ ^ e - normOneVal r₀ ^ e ≠ 0 := by
      intro h
      exact hd (by linear_combination -h)
    have hsq' : IsSquare (normOneVal p₀ ^ e - normOneVal r₀ ^ e) := by
      have hrw : normOneVal p₀ ^ e - normOneVal r₀ ^ e
          = -(normOneVal r₀ ^ e - normOneVal p₀ ^ e) := by ring
      rw [hrw]
      exact hnsq
    refine ⟨_, _, r₀, r₁, p₀, p₁,
      ⟨Units.mk0 _ hd', (mem_normOneUnits_iff_isSquare rfl hq _).mpr hsq'⟩,
      hrr, hpp, hcoll.symm, rfl, rfl, rfl⟩
end PeterfalviProblem
