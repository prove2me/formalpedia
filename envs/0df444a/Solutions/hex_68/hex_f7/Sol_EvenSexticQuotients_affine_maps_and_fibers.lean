-- Prove2me | solution 1 for EvenSexticQuotients.affine_maps_and_fibers
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-12T16:25:15.025792+00:00
-- url     : https://prove2.me/submissions/106d192b-ac70-4e2c-8b26-21f4534ea565

import Mathlib

namespace EvenSexticQuotients

variable {K : Type*} [Field K]

/-- The first map on affine points of an even sextic sends (x,y) to (d x²,d y). -/
private theorem first_cubic {d a b c x y : K}
    (h : y ^ 2 = d * x ^ 6 + a * x ^ 4 + b * x ^ 2 + c) :
    (d * y) ^ 2 = (d * x ^ 2) ^ 3 + a * (d * x ^ 2) ^ 2 + b * d * (d * x ^ 2) + c * d ^ 2 := by
  linear_combination d ^ 2 * h

/-- Multiplying the ordinate by x gives the quartic model of the second quotient. -/
private theorem second_quartic {d a b c x y : K}
    (h : y ^ 2 = d * x ^ 6 + a * x ^ 4 + b * x ^ 2 + c) :
    (x * y) ^ 2 = (x ^ 2) * (d * (x ^ 2) ^ 3 + a * (x ^ 2) ^ 2 + b * x ^ 2 + c) := by
  linear_combination x ^ 2 * h

/-- Away from x = 0, the second map has coordinates (c/x², cy/x³). -/
private theorem second_cubic {d a b c x y : K} (hx : x ≠ 0)
    (h : y ^ 2 = d * x ^ 6 + a * x ^ 4 + b * x ^ 2 + c) :
    (c * y / x ^ 3) ^ 2 =
      (c / x ^ 2) ^ 3 + b * (c / x ^ 2) ^ 2 + (c * a) * (c / x ^ 2) + d * c ^ 2 := by
  field_simp [hx]
  linear_combination c ^ 2 * h

/-- Equality of first-quotient coordinates is precisely the first involution orbit. -/
private theorem first_fiber {d x y x' y' : K} (hd : d ≠ 0) :
    (d * x ^ 2, d * y) = (d * x' ^ 2, d * y') ↔ (x', y') = (x, y) ∨ (x', y') = (-x, y) := by
  constructor
  · intro h
    have hs := mul_left_cancel₀ hd (Prod.mk.inj h).1
    have hy := mul_left_cancel₀ hd (Prod.mk.inj h).2
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs.symm with hx | hx
    · exact Or.inl (Prod.ext hx hy.symm)
    · exact Or.inr (Prod.ext hx hy.symm)
  · rintro (h | h)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      rfl
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      simp

/-- The second cubic map has the simultaneous sign-change orbits as its fibers
on the nonzero abscissa chart. -/
private theorem second_fiber {c x y x' y' : K} (hc : c ≠ 0) (hx : x ≠ 0) (hx' : x' ≠ 0) :
    (c / x ^ 2, c * y / x ^ 3) = (c / x' ^ 2, c * y' / x' ^ 3) ↔
      (x', y') = (x, y) ∨ (x', y') = (-x, -y) := by
  constructor
  · intro h
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    have hs : x' ^ 2 = x ^ 2 := by
      apply mul_left_cancel₀ hc
      exact (div_eq_div_iff (pow_ne_zero _ hx) (pow_ne_zero _ hx')).mp h₁
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h₃ | h₃
    · subst x'
      have hy : y' = y := by
        apply mul_left_cancel₀ hc
        exact ((div_left_inj' (pow_ne_zero 3 hx)).mp h₂).symm
      exact Or.inl (Prod.ext rfl hy)
    · subst x'
      have hy : y' = -y := by
        rw [show (-x) ^ 3 = -(x ^ 3) by ring, div_neg, ← neg_div] at h₂
        have he := (div_left_inj' (pow_ne_zero 3 hx)).mp h₂
        apply mul_left_cancel₀ hc
        linear_combination he
      exact Or.inr (Prod.ext rfl hy)
  · rintro (h | h)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      rfl
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      rw [neg_sq, show (-x) ^ 3 = -(x ^ 3) by ring, mul_neg, neg_div_neg_eq]

private theorem affine_maps_and_fibers {K : Type*} [Field K] (d a b c : K) (hd : d ≠ 0) (hc : c ≠ 0) :
    (∀ x y : K, y ^ 2 = d * x ^ 6 + a * x ^ 4 + b * x ^ 2 + c →
      (d * y) ^ 2 = (d * x ^ 2) ^ 3 + a * (d * x ^ 2) ^ 2 + b * d * (d * x ^ 2) + c * d ^ 2 ∧
      (x ≠ 0 → (c * y / x ^ 3) ^ 2 =
        (c / x ^ 2) ^ 3 + b * (c / x ^ 2) ^ 2 + (c * a) * (c / x ^ 2) + d * c ^ 2)) ∧
    (∀ x y x' y' : K,
      (d * x ^ 2, d * y) = (d * x' ^ 2, d * y') ↔
        (x', y') = (x, y) ∨ (x', y') = (-x, y)) ∧
    (∀ x y x' y' : K, x ≠ 0 → x' ≠ 0 →
      ((c / x ^ 2, c * y / x ^ 3) = (c / x' ^ 2, c * y' / x' ^ 3) ↔
        (x', y') = (x, y) ∨ (x', y') = (-x, -y))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y h
    exact ⟨first_cubic h, fun hx => second_cubic hx h⟩
  · intro x y x' y'
    exact first_fiber hd
  · intro x y x' y' hx hx'
    exact second_fiber hc hx hx'

end EvenSexticQuotients

theorem solution {K : Type*} [Field K] (d a b c : K) (hd : d ≠ 0) (hc : c ≠ 0) :
    (∀ x y : K, y ^ 2 = d * x ^ 6 + a * x ^ 4 + b * x ^ 2 + c →
      (d * y) ^ 2 = (d * x ^ 2) ^ 3 + a * (d * x ^ 2) ^ 2 + b * d * (d * x ^ 2) + c * d ^ 2 ∧
      (x ≠ 0 → (c * y / x ^ 3) ^ 2 =
        (c / x ^ 2) ^ 3 + b * (c / x ^ 2) ^ 2 + (c * a) * (c / x ^ 2) + d * c ^ 2)) ∧
    (∀ x y x' y' : K,
      (d * x ^ 2, d * y) = (d * x' ^ 2, d * y') ↔
        (x', y') = (x, y) ∨ (x', y') = (-x, y)) ∧
    (∀ x y x' y' : K, x ≠ 0 → x' ≠ 0 →
      ((c / x ^ 2, c * y / x ^ 3) = (c / x' ^ 2, c * y' / x' ^ 3) ↔
        (x', y') = (x, y) ∨ (x', y') = (-x, -y))) :=
  EvenSexticQuotients.affine_maps_and_fibers d a b c hd hc
