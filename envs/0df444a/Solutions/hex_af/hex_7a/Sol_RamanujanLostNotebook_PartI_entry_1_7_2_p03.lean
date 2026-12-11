-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_1_7_2_p03
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-11T15:41:57.903887+00:00
-- url     : https://prove2.me/submissions/98016cf3-5e06-4039-940c-7fa0a95c36e3

import Definitions.hex_0e.hex_f7.Def_RamanujanLostNotebook_PartI_ch01_ch1QuadraticProduct
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_24.hex_2d.Def_RamanujanLostNotebook_PartI_shared_thetaPsi
import Definitions.hex_3b.hex_fb.Def_RNotes_P2M_PartI_entry_1_7_2_p03_aux
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_1_7_2_p03`

Title: Golden-ratio product refinement 3.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 1, Entry 1.7.2, p. 30, eq. (iii).
Follows from Entry 1.7.1 (v) (`p71_cross_v` / `p71_cross_v_neg`), the golden-ratio split
β = (1+√5)/2, α = (1−√5)/2, and the orbit-product identity
`D * E10 * (beta*V172 + alpha*U172) = E2 * U172 * V172` (in `entry_1_7_2_p03_aux`).
-/
namespace RamanujanLostNotebook.PartI
open Filter Topology RNotes
open scoped BigOperators

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open Filter Topology RNotes
open scoped BigOperators
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    Multipliable (fun n : ℕ => (1 + (((1 - Real.sqrt 5) / 2 : ℝ) : ℂ) * q ^ (1 + 2 * n) + q ^ (2 * (1 + 2 * n)))) ∧
    (Multipliable (fun n : ℕ => (1 + (-(((1 + Real.sqrt 5) / 2 : ℝ) : ℂ)) * q ^ (1 + 2 * n) + q ^ (2 * (1 + 2 * n)))) ∧
    (((thetaPsi ((q ^ 2))) + ((q * ((Real.sqrt 5 : ℝ) : ℂ)) * (thetaPsi ((q ^ 10))))) = ((eulerF ((q ^ 2))) / ((ch1QuadraticProduct (q) ((((1 - Real.sqrt 5) / 2 : ℝ) : ℂ)) (2) (1)) * (ch1QuadraticProduct (q) ((-(((1 + Real.sqrt 5) / 2 : ℝ) : ℂ))) (2) (1)))))) := by
  have hq10 : ‖q ^ 10‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hq2 : ‖q‖ ^ 2 < 1 := by
    nlinarith [norm_nonneg q, hq]
  have hg : Summable (fun n : ℕ => ‖q‖ ^ (1 + 2 * n)) := by
    have hbase : Summable (fun n : ℕ => (‖q‖ ^ 2) ^ n) :=
      summable_geometric_of_lt_one (sq_nonneg _) hq2
    refine (hbase.mul_left ‖q‖).congr (fun n => ?_)
    rw [← pow_mul]
    nth_rewrite 1 [← pow_one ‖q‖]
    rw [← pow_add]
  have hmult1 : Multipliable (fun n : ℕ =>
      (1 + (((1 - Real.sqrt 5) / 2 : ℝ) : ℂ) * q ^ (1 + 2 * n) + q ^ (2 * (1 + 2 * n)))) := by
    have hs : Summable (fun n : ℕ =>
        ‖(((1 - Real.sqrt 5) / 2 : ℝ) : ℂ) * q ^ (1 + 2 * n) + q ^ (2 * (1 + 2 * n))‖) := by
      refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
        (hg.mul_left (‖(((1 - Real.sqrt 5) / 2 : ℝ) : ℂ)‖ + 1))
      have hp : ‖q‖ ^ (2 * (1 + 2 * n)) ≤ ‖q‖ ^ (1 + 2 * n) :=
        pow_le_pow_of_le_one (norm_nonneg q) hq.le (by omega)
      calc
        ‖(((1 - Real.sqrt 5) / 2 : ℝ) : ℂ) * q ^ (1 + 2 * n) + q ^ (2 * (1 + 2 * n))‖
            ≤ ‖(((1 - Real.sqrt 5) / 2 : ℝ) : ℂ) * q ^ (1 + 2 * n)‖ +
                ‖q ^ (2 * (1 + 2 * n))‖ := norm_add_le _ _
        _ = ‖(((1 - Real.sqrt 5) / 2 : ℝ) : ℂ)‖ * ‖q‖ ^ (1 + 2 * n) +
              ‖q‖ ^ (2 * (1 + 2 * n)) := by rw [norm_mul, norm_pow, norm_pow]
        _ ≤ ‖(((1 - Real.sqrt 5) / 2 : ℝ) : ℂ)‖ * ‖q‖ ^ (1 + 2 * n) +
              ‖q‖ ^ (1 + 2 * n) := by linarith [hp]
        _ = (‖(((1 - Real.sqrt 5) / 2 : ℝ) : ℂ)‖ + 1) * ‖q‖ ^ (1 + 2 * n) := by ring
    refine (multipliable_one_add_of_summable hs).congr (fun n => ?_)
    ring
  have hmult2 : Multipliable (fun n : ℕ =>
      (1 + (-(((1 + Real.sqrt 5) / 2 : ℝ) : ℂ)) * q ^ (1 + 2 * n) + q ^ (2 * (1 + 2 * n)))) := by
    have hs : Summable (fun n : ℕ =>
        ‖(-(((1 + Real.sqrt 5) / 2 : ℝ) : ℂ)) * q ^ (1 + 2 * n) + q ^ (2 * (1 + 2 * n))‖) := by
      refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
        (hg.mul_left (‖-(((1 + Real.sqrt 5) / 2 : ℝ) : ℂ)‖ + 1))
      have hp : ‖q‖ ^ (2 * (1 + 2 * n)) ≤ ‖q‖ ^ (1 + 2 * n) :=
        pow_le_pow_of_le_one (norm_nonneg q) hq.le (by omega)
      calc
        ‖-(((1 + Real.sqrt 5) / 2 : ℝ) : ℂ) * q ^ (1 + 2 * n) + q ^ (2 * (1 + 2 * n))‖
            ≤ ‖-(((1 + Real.sqrt 5) / 2 : ℝ) : ℂ) * q ^ (1 + 2 * n)‖ +
                ‖q ^ (2 * (1 + 2 * n))‖ := norm_add_le _ _
        _ = ‖-(((1 + Real.sqrt 5) / 2 : ℝ) : ℂ)‖ * ‖q‖ ^ (1 + 2 * n) +
              ‖q‖ ^ (2 * (1 + 2 * n)) := by rw [norm_mul, norm_pow, norm_pow]
        _ ≤ ‖-(((1 + Real.sqrt 5) / 2 : ℝ) : ℂ)‖ * ‖q‖ ^ (1 + 2 * n) +
              ‖q‖ ^ (1 + 2 * n) := by linarith [hp]
        _ = (‖-(((1 + Real.sqrt 5) / 2 : ℝ) : ℂ)‖ + 1) * ‖q‖ ^ (1 + 2 * n) := by ring
    refine (multipliable_one_add_of_summable hs).congr (fun n => ?_)
    ring
  refine ⟨hmult1, hmult2, ?_⟩
  rcases eq_or_ne q 0 with rfl | hq0
  · have hQ : ∀ c : ℂ, ch1QuadraticProduct 0 c 2 1 = 1 := by
      intro c
      rw [ch1QuadraticProduct]
      have hfun : (fun k : ℕ => 1 + c * 0 ^ (1 + 2 * k) + 0 ^ (2 * (1 + 2 * k))) =
          fun _ : ℕ => (1 : ℂ) := by
        funext k
        have h1 : (0 : ℂ) ^ (1 + 2 * k) = 0 := zero_pow (by omega)
        have h2 : (0 : ℂ) ^ (2 * (1 + 2 * k)) = 0 := zero_pow (by omega)
        rw [h1, h2]
        ring
      rw [hfun]
      simp
    simp [p71_thetaPsi_zero, p71_eulerF_zero, hQ]
  · have hq2' : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact hq2
    have hplus : (thetaPsi (q ^ 2) + q * thetaPsi (q ^ 10)) * U172 q = E10172 q := by
      simpa only [U172, E10172, pow_one] using p71_cross_v q hq
    have hminus : (thetaPsi (q ^ 2) - q * thetaPsi (q ^ 10)) * V172 q = E10172 q := by
      simpa only [V172, E10172, pow_one] using p71_cross_v_neg q hq
    have hprod : D172 q * E10172 q * (beta * V172 q + alpha * U172 q) =
        E2172 q * U172 q * V172 q := hprod q hq hq0
    have hneg : ∀ k : ℕ, 0 < k → ‖-(q^k)‖ < 1 := by
      intro k hk
      rw [norm_neg]
      exact normPow172 q hq k hk
    have hU0 : U172 q ≠ 0 := by
      rw [U172]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero
        (qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ hq
          (normPow172 q hq 10 (by norm_num)))
        (qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ (hneg 3 (by norm_num))
          (normPow172 q hq 10 (by norm_num))))
        (qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ (hneg 7 (by norm_num))
          (normPow172 q hq 10 (by norm_num))))
        (qPochhammerInfinity_ne_zero_of_norm_lt_one _ _
          (normPow172 q hq 9 (by norm_num)) (normPow172 q hq 10 (by norm_num)))
    have hV0 : V172 q ≠ 0 := by
      rw [V172]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero
        (qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ (by rw [norm_neg]; exact hq)
          (normPow172 q hq 10 (by norm_num)))
        (qPochhammerInfinity_ne_zero_of_norm_lt_one _ _
          (normPow172 q hq 3 (by norm_num)) (normPow172 q hq 10 (by norm_num))))
        (qPochhammerInfinity_ne_zero_of_norm_lt_one _ _
          (normPow172 q hq 7 (by norm_num)) (normPow172 q hq 10 (by norm_num))))
        (qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ (hneg 9 (by norm_num))
          (normPow172 q hq 10 (by norm_num)))
    have hD0 : D172 q ≠ 0 := by
      have hzeta_norm : ‖zeta‖ = 1 := by
        rw [zeta, Complex.norm_exp]; simp
      have h1 : ‖zeta * q‖ < 1 := by
        rw [norm_mul, hzeta_norm, one_mul]; exact hq
      have h2 : ‖zeta^4 * q‖ < 1 := by
        rw [norm_mul, norm_pow, hzeta_norm, one_pow, one_mul]; exact hq
      have h3 : ‖-(zeta^2 * q)‖ < 1 := by
        rw [norm_neg, norm_mul, norm_pow, hzeta_norm, one_pow, one_mul]; exact hq
      have h4 : ‖-(zeta^3 * q)‖ < 1 := by
        rw [norm_neg, norm_mul, norm_pow, hzeta_norm, one_pow, one_mul]; exact hq
      rw [D172, Qa_eq_step2 q hq2', Qb_eq_step2 q hq2']
      exact mul_ne_zero (mul_ne_zero
        (qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ h1 hq2')
        (qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ h2 hq2'))
        (mul_ne_zero
          (qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ h3 hq2')
          (qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ h4 hq2'))
    change (thetaPsi (q ^ 2) + q * ((Real.sqrt 5 : ℝ) : ℂ) * thetaPsi (q ^ 10)) =
        eulerF (q ^ 2) / D172 q
    rw [eq_div_iff hD0]
    have hgoal : (thetaPsi (q ^ 2) + q * ((Real.sqrt 5 : ℝ) : ℂ) * thetaPsi (q ^ 10)) * D172 q *
        (U172 q * V172 q) = E2172 q * (U172 q * V172 q) := by
      have hsplit : thetaPsi (q ^ 2) + q * ((Real.sqrt 5 : ℝ) : ℂ) * thetaPsi (q ^ 10) =
          beta * (thetaPsi (q ^ 2) + q * thetaPsi (q ^ 10)) +
          alpha * (thetaPsi (q ^ 2) - q * thetaPsi (q ^ 10)) := by
        have hbe : beta = (1 + ((Real.sqrt 5 : ℝ) : ℂ)) / 2 := by
          rw [beta]; push_cast; ring
        have hal : alpha = (1 - ((Real.sqrt 5 : ℝ) : ℂ)) / 2 := by
          rw [alpha]; push_cast; ring
        rw [hbe, hal]
        ring
      rw [hsplit]
      rw [show (beta * (thetaPsi (q ^ 2) + q * thetaPsi (q ^ 10)) +
          alpha * (thetaPsi (q ^ 2) - q * thetaPsi (q ^ 10))) * D172 q * (U172 q * V172 q) =
          beta * (((thetaPsi (q ^ 2) + q * thetaPsi (q ^ 10)) * U172 q) * V172 q) * D172 q +
          alpha * (((thetaPsi (q ^ 2) - q * thetaPsi (q ^ 10)) * V172 q) * U172 q) * D172 q by ring]
      rw [hplus]
      rw [hminus]
      rw [show beta * (E10172 q * V172 q) * D172 q +
          alpha * (E10172 q * U172 q) * D172 q =
          D172 q * E10172 q * (beta * V172 q + alpha * U172 q) by ring]
      rw [show E2172 q * (U172 q * V172 q) = E2172 q * U172 q * V172 q by ring]
      exact hprod
    exact mul_right_cancel₀ (mul_ne_zero hU0 hV0) hgoal

