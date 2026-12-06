-- Prove2me | solution 1 for PvsNP.and_cannot_have_strict_filtration_lifting
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-05T21:26:12.547493+00:00
-- url     : https://prove2.me/submissions/5ef9f1a2-59b5-4bcc-839d-4d6251f3401e

import Mathlib

set_option autoImplicit false

set_option autoImplicit false

namespace PvsNP.NilpotentAndObstruction

/-- A perturbation multiplied by a nilpotent element cannot implement
AND on two distinct scalar labels, even with arbitrary separated terms. -/
theorem and_not_nilpotently_perturbed {R : Type*} [CommRing R]
    (lo hi p : R) (distinct : hi ≠ lo) (nilpotent : IsNilpotent p)
    (left right : R → R) (source : R → R → R)
    (congrLow : hi - lo ∣ source hi lo - source lo lo)
    (congrHigh : hi - lo ∣ source hi hi - source lo hi) :
    ¬ (left lo + right lo + p * source lo lo = lo ∧
      left lo + right hi + p * source lo hi = lo ∧
      left hi + right lo + p * source hi lo = lo ∧
      left hi + right hi + p * source hi hi = hi) := by
  rintro ⟨lowLow, lowHigh, highLow, highHigh⟩
  have mixed : p * ((source hi hi - source lo hi) - (source hi lo - source lo lo)) = hi - lo := by
    linear_combination highHigh - lowHigh - highLow + lowLow
  obtain ⟨factor, factors⟩ := dvd_sub congrHigh congrLow
  rw [factors] at mixed
  have nilpotentProduct : IsNilpotent (p * factor) := by
    obtain ⟨n, vanishes⟩ := nilpotent
    exact ⟨n, by rw [mul_pow, vanishes, zero_mul]⟩
  have killed : (1 - p * factor) * (hi - lo) = 0 := by
    linear_combination -mixed
  exact distinct (sub_eq_zero.mp (nilpotentProduct.isUnit_one_sub.mul_right_eq_zero.mp killed))


/-- No finite separating additive filtration can make a direct encoding
of AND into a separated update plus a strictly improving perturbation. -/
theorem and_not_filtration_improving {M : Type*} [AddCommGroup M]
    (lo hi : M) (distinct : hi ≠ lo)
    (level : ℕ → AddSubgroup M) (depth : ℕ)
    (initial : level 0 = ⊤) (terminal : level depth = ⊥)
    (left right : M → M) (perturbation : M → M → M)
    (improves : ∀ i z, hi - lo ∈ level i →
      perturbation hi z - perturbation lo z ∈ level (i + 1)) :
    ¬ (left lo + right lo + perturbation lo lo = lo ∧
      left lo + right hi + perturbation lo hi = lo ∧
      left hi + right lo + perturbation hi lo = lo ∧
      left hi + right hi + perturbation hi hi = hi) := by
  rintro ⟨lowLow, lowHigh, highLow, highHigh⟩
  have mixed : (perturbation hi hi - perturbation lo hi) -
      (perturbation hi lo - perturbation lo lo) = hi - lo := by
    calc
      _ = ((left hi + right hi + perturbation hi hi) -
            (left lo + right hi + perturbation lo hi)) -
          ((left hi + right lo + perturbation hi lo) -
            (left lo + right lo + perturbation lo lo)) := by abel
      _ = _ := by rw [highHigh, lowHigh, highLow, lowLow, sub_self, sub_zero]
  have all (i : ℕ) : hi - lo ∈ level i := by
    induction i with
    | zero => simp [initial]
    | succ i ih =>
      rw [← mixed]
      exact (level (i + 1)).sub_mem (improves i hi ih) (improves i lo ih)
  have final := all depth
  rw [terminal, AddSubgroup.mem_bot] at final
  exact distinct (sub_eq_zero.mp final)

end PvsNP.NilpotentAndObstruction

theorem solution {M : Type} [AddCommGroup M]
    (lo hi : M) (distinct : hi ≠ lo)
    (level : ℕ → AddSubgroup M) (depth : ℕ)
    (initial : level 0 = ⊤) (terminal : level depth = ⊥)
    (left right : M → M) (perturbation : M → M → M)
    (improves : ∀ i z, hi - lo ∈ level i →
      perturbation hi z - perturbation lo z ∈ level (i + 1)) :
    ¬ (left lo + right lo + perturbation lo lo = lo ∧
      left lo + right hi + perturbation lo hi = lo ∧
      left hi + right lo + perturbation hi lo = lo ∧
      left hi + right hi + perturbation hi hi = hi) := by
  exact PvsNP.NilpotentAndObstruction.and_not_filtration_improving lo hi distinct level depth
    initial terminal left right perturbation improves
