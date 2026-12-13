-- Prove2me | solution 1 for ElliottHalberstam.fourCoeff_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:17:28.413618+00:00
-- url     : https://prove2.me/submissions/7806db52-81fb-47f8-b9e1-8b403743cf38

import Mathlib
import Definitions.hex_77.hex_7e.Def_EH_SiegelCoefficients
import Theorems.hex_79.hex_43.Thm_ElliottHalberstam_twist_mul_apply

section
open ArithmeticFunction hiding log
open scoped ComplexOrder
open DirichletCharacter LSeries
open scoped LSeries.notation

namespace ElliottHalberstam

variable {q1 q2 q3 : ℕ}

theorem isMultiplicative_fourCoeff (χ1 : DirichletCharacter ℂ q1) (χ2 : DirichletCharacter ℂ q2)
    (χ3 : DirichletCharacter ℂ q3) : (fourCoeff χ1 χ2 χ3).IsMultiplicative :=
  (isMultiplicative_zetaMul χ1).mul
    ((isMultiplicative_toArithmeticFunction χ2).mul (isMultiplicative_toArithmeticFunction χ3))

theorem fourCoeff_comm (χ1 : DirichletCharacter ℂ q1) (χ2 : DirichletCharacter ℂ q2)
    (χ3 : DirichletCharacter ℂ q3) : fourCoeff χ1 χ2 χ3 = fourCoeff χ2 χ1 χ3 := by
  rw [fourCoeff, fourCoeff, zetaMul, zetaMul]; ring

set_option backward.isDefEq.respectTransparency.types false in
theorem fourCoeff_prime_pow_nonneg {χ1 : DirichletCharacter ℂ q1}
    {χ2 : DirichletCharacter ℂ q2} {χ3 : DirichletCharacter ℂ q3} (hχ1 : χ1 ^ 2 = 1)
    (hχ2 : χ2 ^ 2 = 1) (h3 : ∀ n : ℕ, χ3 n = χ1 n * χ2 n) {p : ℕ} (hp : p.Prime)
    (hcond : χ2 p ≠ -1 ∨ χ1 p = -1) (k : ℕ) : 0 ≤ fourCoeff χ1 χ2 χ3 (p ^ k) := by
  rw [fourCoeff, ArithmeticFunction.mul_apply]
  refine Finset.sum_nonneg fun x hx ↦ ?_
  rw [twist_mul_apply h3]
  refine mul_nonneg (zetaMul_nonneg hχ1 _) ?_
  obtain ⟨hmul, -⟩ := Nat.mem_divisorsAntidiagonal.mp hx
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp).mp (Dvd.intro_left _ hmul)
  rw [hj, Nat.cast_pow, map_pow]
  rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hχ2 p with h | h | h
  · rw [h]; exact mul_nonneg (pow_nonneg le_rfl j) (zetaMul_nonneg hχ1 _)
  · rw [h, one_pow, one_mul]; exact zetaMul_nonneg hχ1 _
  · have ha : χ1 p = -1 := hcond.resolve_left (not_not.mpr h)
    have hz : zetaMul χ1 (p ^ j) = if Even j then 1 else 0 := by
      simp only [zetaMul, toArithmeticFunction, coe_zeta_mul_apply, coe_mk,
        Nat.sum_divisors_prime_pow hp, pow_eq_zero_iff', hp.ne_zero, ne_eq, false_and,
        ↓reduceIte, Nat.cast_pow, map_pow, ha, neg_one_geom_sum]
      by_cases he : Even j <;> simp [he, Nat.even_add_one]
    rw [h, hz]
    split_ifs with he
    · rw [he.neg_one_pow, one_mul]; exact zero_le_one
    · rw [mul_zero]

end ElliottHalberstam
end

open ArithmeticFunction hiding log
open scoped ComplexOrder
open DirichletCharacter LSeries
open scoped LSeries.notation
open ElliottHalberstam
variable {q1 q2 q3 : ℕ}
theorem solution {χ1 : DirichletCharacter ℂ q1} {χ2 : DirichletCharacter ℂ q2}
    {χ3 : DirichletCharacter ℂ q3} (hχ1 : χ1 ^ 2 = 1) (hχ2 : χ2 ^ 2 = 1)
    (h3 : ∀ n : ℕ, χ3 n = χ1 n * χ2 n) (n : ℕ) : 0 ≤ fourCoeff χ1 χ2 χ3 n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [(isMultiplicative_fourCoeff χ1 χ2 χ3).multiplicative_factorization _ hn]
  refine Finset.prod_nonneg fun p hp ↦ ?_
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors (Nat.support_factorization n ▸ hp)
  by_cases hcond : χ2 p ≠ -1 ∨ χ1 p = -1
  · exact fourCoeff_prime_pow_nonneg hχ1 hχ2 h3 hpp hcond _
  · rw [not_or, not_not] at hcond
    rw [fourCoeff_comm]
    exact fourCoeff_prime_pow_nonneg hχ2 hχ1 (fun m ↦ by rw [h3, mul_comm]) hpp
      (Or.inl hcond.2) _
