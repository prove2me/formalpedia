-- Prove2me | solution 1 for PeterfalviProblem.CollisionPair.left_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:49:10.219499+00:00
-- url     : https://prove2.me/submissions/e1e00be3-47d7-45b4-a1f2-026ba25b31d8

import Definitions.hex_08.hex_06.Def_PeterfalviProblem_Algebra_FrobeniusCyclicModule
import Definitions.hex_a8.hex_fa.Def_PeterfalviProblem_Proof_CommutingSubgroup
import Definitions.hex_18.hex_53.Def_PeterfalviProblem_Proof_PairComposition

set_option autoImplicit false
open PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]
namespace PeterfalviProblem
namespace CollisionPair
theorem _root_.solution {e : ℕ}
    (hcube : ∀ z : GaloisField p q, z ^ (e * e * e) = z)
    {S S' : GaloisField p q} (hpair : CollisionPair p q e S S') : S ≠ 0 := by
  obtain ⟨p₀, p₁, r₀, r₁, d₀, hpp, -, -, -, hS, -⟩ := hpair
  rw [hS]
  refine mul_ne_zero ?_ (pow_ne_zero _ (Units.ne_zero _))
  intro hzero
  have hEq : normOneVal p₁ ^ (e * e) = normOneVal p₀ ^ (e * e) := by
    linear_combination hzero
  have hinj : normOneVal p₁ = normOneVal p₀ := by
    have h1 := hcube (normOneVal p₁)
    have h2 := hcube (normOneVal p₀)
    calc normOneVal p₁ = (normOneVal p₁ ^ (e * e)) ^ e := by rw [← pow_mul, h1]
      _ = (normOneVal p₀ ^ (e * e)) ^ e := by rw [hEq]
      _ = normOneVal p₀ := by rw [← pow_mul, h2]
  rw [hpp] at hinj
  exact one_ne_zero (by linear_combination -hinj)
end CollisionPair
end PeterfalviProblem
