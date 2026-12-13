-- Prove2me | solution 1 for ElliottHalberstam.exists_four_bound
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:26:01.6606+00:00
-- url     : https://prove2.me/submissions/a76ff384-63d1-4439-95b1-f5ae9973f20a

import Mathlib
import Definitions.hex_7d.hex_d5.Def_EH_SiegelTheorem
import Theorems.hex_14.hex_1c.Thm_ElliottHalberstam_exists_norm_LFunction_le_of_half_le_re
import Theorems.hex_9d.hex_a6.Thm_ElliottHalberstam_fourCoeff_nonneg
import Theorems.hex_5b.hex_60.Thm_ElliottHalberstam_LSeries_fourCoeff
import Theorems.hex_cb.hex_4b.Thm_ElliottHalberstam_exists_residue_lower_bound
import Theorems.hex_8a.hex_b2.Thm_ElliottHalberstam_LFunction_one_pos
import Theorems.hex_c0.hex_51.Thm_ElliottHalberstam_sphere_re_norm

section
open Finset Filter Topology

namespace ElliottHalberstam

variable {q : ℕ} [NeZero q]

/-- The same for a non-principal Dirichlet character. -/
theorem exists_norm_LFunction_char_le_of_half_le_re :
    ∃ K > (0 : ℝ), ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ s : ℂ, 1 / 2 ≤ s.re → ‖DirichletCharacter.LFunction χ s‖ ≤ K * q * ‖s‖ := by
  obtain ⟨K, hK, h⟩ := exists_norm_LFunction_le_of_half_le_re
  exact ⟨K, hK, fun q _ χ hχ s hs ↦
    h q (fun i ↦ χ i) (MulChar.sum_eq_zero_of_ne_one hχ) (fun i ↦ χ.norm_le_one i) s hs⟩

end ElliottHalberstam
end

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

theorem LSeriesSummable_toArithmeticFunction {N : ℕ} (χ : DirichletCharacter ℂ N) {s : ℂ}
    (hs : 1 < s.re) : LSeriesSummable ↗(toArithmeticFunction (χ ·)) s :=
  (LSeriesSummable_congr _ fun h ↦ (χ.apply_eq_toArithmeticFunction_apply h).symm).mpr
    (χ.LSeriesSummable_of_one_lt_re hs)

theorem LSeriesSummable_fourCoeff (χ1 : DirichletCharacter ℂ q1) (χ2 : DirichletCharacter ℂ q2)
    (χ3 : DirichletCharacter ℂ q3) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable ↗(fourCoeff χ1 χ2 χ3) s :=
  ArithmeticFunction.LSeriesSummable_mul (LSeriesSummable_zetaMul χ1 hs)
    (ArithmeticFunction.LSeriesSummable_mul (LSeriesSummable_toArithmeticFunction χ2 hs)
      (LSeriesSummable_toArithmeticFunction χ3 hs))

end ElliottHalberstam
end

section
open Finset Filter Topology
open ArithmeticFunction hiding log
open scoped ComplexOrder LSeries.notation
open DirichletCharacter

namespace ElliottHalberstam

theorem mul_rpow_le {A x e : ℝ} (hA : 1 ≤ A) (hx : 0 ≤ x) (he1 : e ≤ 1) :
    (A * x) ^ e ≤ A * x ^ e := by
  rw [Real.mul_rpow (by linarith) hx]
  exact mul_le_mul_of_nonneg_right
    ((Real.rpow_le_rpow_of_exponent_le hA he1).trans_eq (Real.rpow_one A))
    (Real.rpow_nonneg hx _)

end ElliottHalberstam
end

open Finset Filter Topology
open ArithmeticFunction hiding log
open scoped ComplexOrder LSeries.notation
open DirichletCharacter
open ElliottHalberstam
theorem solution :
    ∃ C > (0 : ℝ), ∀ (q1 : ℕ) [NeZero q1] (χ1 : DirichletCharacter ℂ q1) (q2 : ℕ) [NeZero q2]
      (χ2 : DirichletCharacter ℂ q2) (q3 : ℕ) [NeZero q3] (χ3 : DirichletCharacter ℂ q3),
      χ1 ≠ 1 → χ1 ^ 2 = 1 → χ2 ≠ 1 → χ2 ^ 2 = 1 → χ3 ≠ 1 → χ3 ^ 2 = 1 →
      (∀ n : ℕ, χ3 n = χ1 n * χ2 n) → (q3 : ℝ) ≤ q1 * q2 →
      ∀ β : ℝ, 7 / 8 ≤ β → β < 1 → LFunction χ1 β = 0 →
      1 - β ≤ C * ((q1 : ℝ) * q2) ^ (16 * (1 - β))
        * (‖LFunction χ1 1‖ * ‖LFunction χ2 1‖ * ‖LFunction χ3 1‖) := by
  obtain ⟨C0, hC0, h0⟩ := exists_residue_lower_bound
  obtain ⟨K, hK, hKb⟩ := exists_norm_LFunction_char_le_of_half_le_re
  set A : ℝ := 4 * max K 1 with hA
  have hK'1 : 1 ≤ max K 1 := le_max_right _ _
  have hKK' : K ≤ max K 1 := le_max_left _ _
  have hA1 : 1 ≤ A := by rw [hA]; linarith
  refine ⟨C0 * A ^ 3, by positivity, fun q1 _ χ1 q2 _ χ2 q3 _ χ3 hχ1 hχ1sq hχ2 hχ2sq hχ3 hχ3sq
    h3 hq3 β hβ hβ1 hzero ↦ ?_⟩
  have hq1 : (1 : ℝ) ≤ q1 := by exact_mod_cast (NeZero.one_le : 1 ≤ q1)
  have hq2 : (1 : ℝ) ≤ q2 := by exact_mod_cast (NeZero.one_le : 1 ≤ q2)
  have hq3' : (1 : ℝ) ≤ q3 := by exact_mod_cast (NeZero.one_le : 1 ≤ q3)
  set Q : ℝ := (q1 : ℝ) * q2 with hQ
  have hQ1 : 1 ≤ Q := one_le_mul_of_one_le_of_one_le hq1 hq2
  obtain ⟨l1, hl1, hL1⟩ := LFunction_one_pos hχ1 hχ1sq
  obtain ⟨l2, hl2, hL2⟩ := LFunction_one_pos hχ2 hχ2sq
  obtain ⟨l3, hl3, hL3⟩ := LFunction_one_pos hχ3 hχ3sq
  have hnorm : ∀ {l : ℝ}, 0 < l → ‖((l : ℝ) : ℂ)‖ = l := fun {l} hl ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hl]
  have hbd : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 → ∀ s : ℂ,
      1 / 2 ≤ s.re → ‖s‖ ≤ 7 / 2 → ‖LFunction χ s‖ ≤ A * q := by
    intro q _ χ hχ s hs hs2
    have hq : (1 : ℝ) ≤ q := by exact_mod_cast (NeZero.one_le : 1 ≤ q)
    refine (hKb q χ hχ s hs).trans ?_
    have h1 : K * q * ‖s‖ ≤ max K 1 * q * (7 / 2) := by gcongr
    have h2 : (0 : ℝ) ≤ max K 1 * q := by positivity
    rw [hA]; linarith
  set P : ℂ → ℂ := fun s ↦ LFunction χ1 s * (LFunction χ2 s * LFunction χ3 s) with hP
  have hPd : Differentiable ℂ P :=
    (differentiable_LFunction hχ1).mul
      ((differentiable_LFunction hχ2).mul (differentiable_LFunction hχ3))
  have hprod : ∀ s : ℂ, 1 / 2 ≤ s.re → ‖s‖ ≤ 7 / 2 → ‖P s‖ ≤ A ^ 3 * Q ^ 2 := by
    intro s hs hs2
    rw [hP]; simp only
    rw [norm_mul, norm_mul]
    have b1 := hbd q1 χ1 hχ1 s hs hs2
    have b2 := hbd q2 χ2 hχ2 s hs hs2
    have b3 := hbd q3 χ3 hχ3 s hs hs2
    have b3' : ‖LFunction χ3 s‖ ≤ A * Q := b3.trans (mul_le_mul_of_nonneg_left hq3 (by linarith))
    calc ‖LFunction χ1 s‖ * (‖LFunction χ2 s‖ * ‖LFunction χ3 s‖)
        ≤ A * q1 * (A * q2 * (A * Q)) := by gcongr
      _ = A ^ 3 * Q ^ 2 := by rw [hQ]; ring
  have hP1 : P 1 = ((l1 * (l2 * l3) : ℝ) : ℂ) := by
    rw [hP]; simp only; rw [hL1, hL2, hL3]; push_cast; ring
  have hlam0 : 0 ≤ l1 * (l2 * l3) := by positivity
  have hlamB : l1 * (l2 * l3) ≤ A ^ 3 * Q ^ 2 := by
    have := hprod 1 (by norm_num) (by norm_num)
    rwa [hP1, hnorm (by positivity)] at this
  have hB1 : 1 ≤ A ^ 3 * Q ^ 2 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hA1) (one_le_pow₀ hQ1)
  have hneg : (riemannZeta β * P β).re ≤ 0 := by
    rw [hP]; simp only; rw [hzero]; simp
  have h := h0 (fourCoeff χ1 χ2 χ3) (fourCoeff_nonneg hχ1sq hχ2sq h3)
    (isMultiplicative_fourCoeff χ1 χ2 χ3).map_one
    (fun s hs ↦ LSeriesSummable_fourCoeff χ1 χ2 χ3 hs) P hPd
    (fun s hs ↦ LSeries_fourCoeff χ1 χ2 χ3 hs) (l1 * (l2 * l3)) (A ^ 3 * Q ^ 2) hlam0 hP1 hB1
    hlamB (fun s hs ↦ hprod s (sphere_re_norm hs).1 (sphere_re_norm hs).2) β hβ hβ1 hneg
  have hQ0 : 0 ≤ Q := by linarith
  have hpow : (A ^ 3 * Q ^ 2) ^ (8 * (1 - β)) ≤ A ^ 3 * Q ^ (16 * (1 - β)) := by
    refine (mul_rpow_le (one_le_pow₀ hA1) (by positivity) (by linarith)).trans_eq ?_
    rw [← Real.rpow_natCast Q 2, ← Real.rpow_mul hQ0]
    congr 2; push_cast; ring
  rw [hL1, hL2, hL3, hnorm hl1, hnorm hl2, hnorm hl3]
  calc 1 - β ≤ C0 * (A ^ 3 * Q ^ 2) ^ (8 * (1 - β)) * (l1 * (l2 * l3)) := h
    _ ≤ C0 * (A ^ 3 * Q ^ (16 * (1 - β))) * (l1 * (l2 * l3)) := by gcongr
    _ = C0 * A ^ 3 * Q ^ (16 * (1 - β)) * (l1 * l2 * l3) := by ring
