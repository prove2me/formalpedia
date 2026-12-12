-- Prove2me | solution 1 for QuadraticNormSquare.isSquare_norm_iff
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-12T16:27:21.490101+00:00
-- url     : https://prove2.me/submissions/ced7ccfd-d14d-4a4b-b8ef-4b4399aeb2cd

import Mathlib

open QuadraticAlgebra

namespace QuadraticNormSquare

variable {K : Type*} [Field K] {d : K}

/-- For a square norm, the scalar shift by either square root has a square
which is an explicit scalar multiple of the original element. -/
private theorem square_add_scalar (z : QuadraticAlgebra K d 0) (m : K) (hm : z.norm = m ^ 2) :
    (z + algebraMap K (QuadraticAlgebra K d 0) m) ^ 2 =
      algebraMap K (QuadraticAlgebra K d 0) (2 * (z.re + m)) * z := by
  have hnorm : z.re * z.re - d * z.im * z.im = m ^ 2 := by
    simpa [norm_def] using hm
  rw [pow_two]
  ext
  · simp only [← C_eq_algebraMap, re_mul, re_add, im_add, re_C, im_C, add_zero]
    linear_combination -hnorm
  · simp only [← C_eq_algebraMap, im_mul, re_add, im_add, re_C, im_C, add_zero]
    ring

private theorem choose_square_root (z : QuadraticAlgebra K d 0) (hz : z ≠ 0)
    (hd : d ≠ 0) (h₂ : (2 : K) ≠ 0) (m : K) (hm : z.norm = m ^ 2) :
    ∃ m' : K, z.norm = m' ^ 2 ∧ z.re + m' ≠ 0 := by
  by_cases hp : z.re + m = 0
  · refine ⟨-m, by simpa only [neg_sq] using hm, ?_⟩
    intro hn
    have hm2 : 2 * m = 0 := by linear_combination hp - hn
    have hm0 : m = 0 := (mul_eq_zero.mp hm2).resolve_left h₂
    have hr : z.re = 0 := by simpa [hm0] using hp
    have hnorm : d * z.im ^ 2 = 0 := by
      have he : -(d * z.im ^ 2) = 0 := by
        simpa [norm_def, hr, hm0, sq, mul_assoc] using hm
      exact neg_eq_zero.mp he
    have hi : z.im = 0 := by
      have him := (mul_eq_zero.mp hnorm).resolve_left hd
      simpa only [pow_two, mul_self_eq_zero] using him
    exact hz (QuadraticAlgebra.ext hr hi)
  · exact ⟨m, hm, hp⟩

/-- In a quadratic algebra with nonzero discriminant parameter, an element has
square norm exactly when it is a nonzero base scalar times a square. -/
private theorem isSquare_norm_iff (d : K) (hd : d ≠ 0) (h₂ : (2 : K) ≠ 0)
    (z : QuadraticAlgebra K d 0) :
    IsSquare z.norm ↔
      ∃ δ : K, δ ≠ 0 ∧ ∃ β : QuadraticAlgebra K d 0,
        z = algebraMap K (QuadraticAlgebra K d 0) δ * β ^ 2 := by
  constructor
  · rintro ⟨m, hm⟩
    have hm' : z.norm = m ^ 2 := by rwa [pow_two]
    by_cases hz : z = 0
    · exact ⟨1, one_ne_zero, 0, by simp [hz]⟩
    obtain ⟨v, hv, hsum⟩ := choose_square_root z hz hd h₂ m hm'
    let k := 2 * (z.re + v)
    have hk : k ≠ 0 := mul_ne_zero h₂ hsum
    refine ⟨k⁻¹, inv_ne_zero hk, z + algebraMap K (QuadraticAlgebra K d 0) v, ?_⟩
    rw [square_add_scalar z v hv]
    change z = algebraMap K (QuadraticAlgebra K d 0) k⁻¹ *
      (algebraMap K (QuadraticAlgebra K d 0) k * z)
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hk, map_one, one_mul]
  · rintro ⟨δ, _, β, rfl⟩
    refine ⟨δ * β.norm, ?_⟩
    rw [map_mul, map_pow, QuadraticAlgebra.norm_algebraMap]
    ring

end QuadraticNormSquare

theorem solution {K : Type*} [Field K] (d : K) (hd : d ≠ 0) (h₂ : (2 : K) ≠ 0)
    (z : QuadraticAlgebra K d 0) :
    IsSquare z.norm ↔
      ∃ δ : K, δ ≠ 0 ∧ ∃ β : QuadraticAlgebra K d 0,
        z = algebraMap K (QuadraticAlgebra K d 0) δ * β ^ 2 :=
  QuadraticNormSquare.isSquare_norm_iff d hd h₂ z
