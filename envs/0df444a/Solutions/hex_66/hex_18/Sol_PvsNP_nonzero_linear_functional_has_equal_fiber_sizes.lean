-- Prove2me | solution 1 for PvsNP.nonzero_linear_functional_has_equal_fiber_sizes
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-05T20:21:45.983091+00:00
-- url     : https://prove2.me/submissions/9013aefb-125c-4519-8f41-e089e58811c4

import Mathlib

namespace PvsNP.ModularGroupActions

open scoped BigOperators

section Fiber

variable {Index Scalar : Type*} [Fintype Index] [Field Scalar]

def evaluate (pivot : Scalar) (coefficient : Index → Scalar)
    (word : Option Index → Scalar) : Scalar :=
  pivot * word none + ∑ j, coefficient j * word (some j)

def fiberEquiv (pivot : Scalar) (nonzero : pivot ≠ 0)
    (coefficient : Index → Scalar) (target : Scalar) :
    {word : Option Index → Scalar // evaluate pivot coefficient word = target} ≃
      (Index → Scalar) where
  toFun word j := word.1 (some j)
  invFun rest := ⟨fun index => match index with
      | none => (target - ∑ j, coefficient j * rest j) / pivot
      | some j => rest j,
    by
      simp only [evaluate]
      rw [mul_comm pivot, div_mul_cancel₀ _ nonzero, sub_add_cancel]⟩
  left_inv word := by
    apply Subtype.ext
    funext index
    cases index with
    | some j => rfl
    | none =>
        change (target - ∑ j, coefficient j * word.1 (some j)) / pivot = word.1 none
        apply (div_eq_iff nonzero).mpr
        exact (congrArg (fun x => x - ∑ j, coefficient j * word.1 (some j))
          word.2.symm).trans (by simp [evaluate, mul_comm])
  right_inv _ := rfl

/-- Once one nonzero coordinate is singled out, each target has exactly one
completion per assignment to the remaining coordinates. -/
theorem fiber_card [Fintype Scalar] (pivot : Scalar) (nonzero : pivot ≠ 0)
    (coefficient : Index → Scalar) (target : Scalar) :
    Nat.card {word : Option Index → Scalar // evaluate pivot coefficient word = target} =
      (Fintype.card Scalar) ^ (Fintype.card Index) := by
  classical
  rw [Nat.card_congr (fiberEquiv pivot nonzero coefficient target),
    Nat.card_eq_fintype_card, Fintype.card_fun]

end Fiber

section FixedPoint

variable {p : ℕ} [Fact p.Prime] {GroupType Vector : Type*}
variable [Group GroupType] [AddCommGroup Vector] [Finite Vector]
  [Module (ZMod p) Vector] [Module.Finite (ZMod p) Vector] [DistribMulAction GroupType Vector]

/-- The first line of an invariant flag for a linear action of a p-group. -/
theorem exists_nonzero_fixed_vector (action : IsPGroup p GroupType)
    (positiveDimension : 0 < Module.finrank (ZMod p) Vector) :
    ∃ v : Vector, v ≠ 0 ∧ ∀ g : GroupType, g • v = v := by
  have divisible : p ∣ Nat.card Vector := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
    exact dvd_pow_self _ (ne_of_gt positiveDimension)
  have zeroFixed : (0 : Vector) ∈ MulAction.fixedPoints GroupType Vector := by
    intro g
    exact smul_zero g
  obtain ⟨v, fixed, distinct⟩ :=
    action.exists_fixed_point_of_prime_dvd_card_of_fixed_point Vector divisible zeroFixed
  exact ⟨v, distinct.symm, fixed⟩

end FixedPoint

end PvsNP.ModularGroupActions

open scoped BigOperators

theorem solution {Index Scalar : Type} [Fintype Index] [Field Scalar] [Fintype Scalar]
    (pivot : Scalar) (nonzero : pivot ≠ 0)
    (coefficient : Index → Scalar) (target : Scalar) :
    Nat.card {word : Option Index → Scalar //
      pivot * word none + (∑ j, coefficient j * word (some j)) = target} =
      (Fintype.card Scalar) ^ (Fintype.card Index) := by
  exact PvsNP.ModularGroupActions.fiber_card pivot nonzero coefficient target
