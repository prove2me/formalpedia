-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_1_4_1_p02
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-08T23:49:27.315184+00:00
-- url     : https://prove2.me/submissions/8f55d6ac-be68-4fa7-be85-5bd450c3945b

import Definitions.hex_0e.hex_f7.Def_RamanujanLostNotebook_PartI_ch01_ch1QuadraticProduct
import Definitions.hex_07.hex_f3.Def_RamanujanLostNotebook_PartI_ch01_ch1SqrtPoch
import Definitions.hex_90.hex_18.Def_RamanujanLostNotebook_PartI_ch01_ch1SqrtR
import Definitions.hex_e0.hex_07.Def_RamanujanLostNotebook_PartI_ch01_ch1SquareRoot
import Definitions.hex_3f.hex_3b.Def_RNotes_P2M_PartI_entry_1_4_1_aux2
import Definitions.hex_3a.hex_83.Def_RNotes_P2M_PartI_entry_1_4_1_p01_aux
import Definitions.hex_15.hex_98.Def_RNotes_P2M_PartI_entry_1_4_1_orbit
import Mathlib

set_option linter.all false
set_option linter.deprecated false

open Filter
open RNotes
open RNotes.P2M.PartI.Lemma124
open scoped Topology

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_1_4_1_p02`

Title: Factorization with beta, power 1.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 1, Entry 1.4.1, p. 21, eq. (1.4.2).
Follows from: the beta theta dissection `theta_dissection_beta_x` in
`entry_1_4_1_aux2.lean`, and the square-root collapse of `entry_1_4_1_p01.lean`
with the roles of `Qa` and `Qb` exchanged.
-/
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (t : ℂ) (ht : t.re < 0) :
    Multipliable (fun n : ℕ => 1 / (1 + (((1 + Real.sqrt 5) / 2 : ℝ) : ℂ) * (Complex.exp ((t / 5))) ^ (1 + 1 * n) + (Complex.exp ((t / 5))) ^ (2 * (1 + 1 * n))) ^ 1) ∧
    (Multipliable (fun n : ℕ => (1 + (((1 + Real.sqrt 5) / 2 : ℝ) : ℂ) * (Complex.exp ((t / 5))) ^ (1 + 1 * n) + (Complex.exp ((t / 5))) ^ (2 * (1 + 1 * n)))) ∧
    ((((1 / (ch1SqrtR (t))) ^ 1) - (((((1 + Real.sqrt 5) / 2 : ℝ) : ℂ) * (ch1SqrtR (t))) ^ 1)) = ((((Complex.exp ((((-t) * 1) / 10))) * (ch1SqrtPoch ((Complex.exp (t))) ((Complex.exp (t))))) / (ch1SqrtPoch (((Complex.exp (t)) ^ 5)) (((Complex.exp (t)) ^ 5)))) / ((ch1QuadraticProduct ((Complex.exp ((t / 5)))) ((((1 + Real.sqrt 5) / 2 : ℝ) : ℂ)) (1) (1)) ^ 1)))) := by
  have hx : ‖Complex.exp (t/5)‖ < 1 := by
    rw [Complex.norm_exp, Real.exp_lt_one_iff]
    simp
    linarith
  have hquad : Multipliable (fun n : ℕ => (1 + (((1 + Real.sqrt 5) / 2 : ℝ) : ℂ) * (Complex.exp (t / 5)) ^ (1 + 1 * n) + (Complex.exp (t / 5)) ^ (2 * (1 + 1 * n)))) :=
    quadratic_multipliable (Complex.exp (t/5)) (((1 + Real.sqrt 5) / 2 : ℝ) : ℂ) hx
  have hrecip : Multipliable (fun n : ℕ => 1 / (1 + (((1 + Real.sqrt 5) / 2 : ℝ) : ℂ) * (Complex.exp (t / 5)) ^ (1 + 1 * n) + (Complex.exp (t / 5)) ^ (2 * (1 + 1 * n))) ^ 1) :=
    quadratic_recip_multipliable (Complex.exp (t/5)) (((1 + Real.sqrt 5) / 2 : ℝ) : ℂ) hx
  refine ⟨hrecip, hquad, ?_⟩
  -- Step 0: name the quantities.
  let q : ℂ := Complex.exp t
  let x : ℂ := Complex.exp (t/5)
  let β : ℂ := (((1 + Real.sqrt 5) / 2 : ℝ) : ℂ)
  let S1 : ℂ := ch1SqrtPoch (q^1) (q^5)
  let S2 : ℂ := ch1SqrtPoch (q^2) (q^5)
  let S3 : ℂ := ch1SqrtPoch (q^3) (q^5)
  let S4 : ℂ := ch1SqrtPoch (q^4) (q^5)
  let P : ℂ := ch1SqrtPoch q q
  let P5 : ℂ := ch1SqrtPoch (q^5) (q^5)
  let Qa : ℂ := ch1QuadraticProduct q alpha 1 1
  let Qb : ℂ := ch1QuadraticProduct q beta 1 1
  let Qax : ℂ := ch1QuadraticProduct x alpha 1 1
  let Qbx : ℂ := ch1QuadraticProduct x beta 1 1
  let E : ℂ := RNotes.eulerFunction q
  let Ex : ℂ := RNotes.eulerFunction x
  let E5 : ℂ := RNotes.eulerFunction (q^5)
  let M : ℂ := E / E5
  let A1 : ℂ := RNotes.qPochhammerInfinity (q^1) (q^5)
  let A2 : ℂ := RNotes.qPochhammerInfinity (q^2) (q^5)
  let A3 : ℂ := RNotes.qPochhammerInfinity (q^3) (q^5)
  let A4 : ℂ := RNotes.qPochhammerInfinity (q^4) (q^5)
  let D : ℂ := RNotes.ramanujanTheta (-(q^2)) (-(q^3))
  let U : ℂ := A1 * A4 / (A2 * A3)
  let W : ℂ := S1 * S4 / (S2 * S3)
  let s : ℂ := ch1SqrtR t
  have hq : ‖q‖ < 1 := by
    dsimp only [q]
    rw [Complex.norm_exp]
    exact Real.exp_lt_one_iff.mpr ht
  have hq1 : ‖q^1‖ < 1 := by simpa using hq
  have hq2 : ‖q^2‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hq3 : ‖q^3‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hq4 : ‖q^4‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hq5 : ‖q^5‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  -- Step A: the coherent root of R is the exponential prefactor times S1*S4/(S2*S3).
  have hs : s = Complex.exp (t/10) * W := by
    have e2 : Complex.exp (2 * t) = (Complex.exp t)^2 := Complex.exp_nat_mul t 2
    have e3 : Complex.exp (3 * t) = (Complex.exp t)^3 := Complex.exp_nat_mul t 3
    have e4 : Complex.exp (4 * t) = (Complex.exp t)^4 := Complex.exp_nat_mul t 4
    have e5 : Complex.exp (5 * t) = (Complex.exp t)^5 := Complex.exp_nat_mul t 5
    dsimp only [s, W, S1, S2, S3, S4, q]
    rw [ch1SqrtR, e2, e3, e4, e5]
    ring
  -- Step B: the factorwise square roots square to the q-products.
  have hS1 : S1^2 = A1 := by
    dsimp only [S1, A1]
    exact ch1SqrtPoch_sq (q^1) (q^5) hq5
      (fun n => one_sub_mul_pow_re_pos (q^1) (q^5) hq1 hq5 n)
  have hS2 : S2^2 = A2 := by
    dsimp only [S2, A2]
    exact ch1SqrtPoch_sq (q^2) (q^5) hq5
      (fun n => one_sub_mul_pow_re_pos (q^2) (q^5) hq2 hq5 n)
  have hS3 : S3^2 = A3 := by
    dsimp only [S3, A3]
    exact ch1SqrtPoch_sq (q^3) (q^5) hq5
      (fun n => one_sub_mul_pow_re_pos (q^3) (q^5) hq3 hq5 n)
  have hS4 : S4^2 = A4 := by
    dsimp only [S4, A4]
    exact ch1SqrtPoch_sq (q^4) (q^5) hq5
      (fun n => one_sub_mul_pow_re_pos (q^4) (q^5) hq4 hq5 n)
  have hP : P^2 = E := by
    dsimp only [P, E]
    rw [RNotes.eulerFunction]
    exact ch1SqrtPoch_sq q q hq (fun n => one_sub_mul_pow_re_pos q q hq hq n)
  have hP5 : P5^2 = E5 := by
    dsimp only [P5, E5]
    rw [RNotes.eulerFunction]
    exact ch1SqrtPoch_sq (q^5) (q^5) hq5
      (fun n => one_sub_mul_pow_re_pos (q^5) (q^5) hq5 hq5 n)
  have hP_eq : P = S1 * S2 * S3 * S4 * P5 := by
    have hdis := ch1SqrtPoch_p_dissection q q hq hq
    dsimp only [P, S1, S2, S3, S4, P5]
    rw [hdis, Fin.prod_univ_five]
    have e0 : q * q^(↑(0:Fin 5) : ℕ) = q^1 := by change q * q^0 = q^1; simp
    have e1 : q * q^(↑(1:Fin 5) : ℕ) = q^2 := by change q * q^1 = q^2; ring
    have e2 : q * q^(↑(2:Fin 5) : ℕ) = q^3 := by change q * q^2 = q^3; ring
    have e3 : q * q^(↑(3:Fin 5) : ℕ) = q^4 := by change q * q^3 = q^4; ring
    have e4 : q * q^(↑(4:Fin 5) : ℕ) = q^5 := by change q * q^4 = q^5; ring
    rw [e0, e1, e2, e3, e4]
  have hWU : W^2 = U := by
    dsimp only [W, U]
    rw [div_pow, mul_pow, mul_pow, hS1, hS2, hS3, hS4]
  -- Nonvanishing and theta-product evaluations.
  have hq0 : q ≠ 0 := by
    dsimp only [q]; exact Complex.exp_ne_zero _
  have hA1 : A1 ≠ 0 := by
    dsimp only [A1]; exact RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one (q^1) (q^5) hq1 hq5
  have hA2 : A2 ≠ 0 := by
    dsimp only [A2]; exact RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one (q^2) (q^5) hq2 hq5
  have hA3 : A3 ≠ 0 := by
    dsimp only [A3]; exact RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one (q^3) (q^5) hq3 hq5
  have hA4 : A4 ≠ 0 := by
    dsimp only [A4]; exact RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one (q^4) (q^5) hq4 hq5
  have hE5 : E5 ≠ 0 := by
    dsimp only [E5]; rw [RNotes.eulerFunction]
    exact RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one (q^5) (q^5) hq5 hq5
  have hD1 : ramanujanTheta (-(q^1)) (-(q^4)) = A1 * A4 * E5 := by
    have h := theta_product_q q hq hq0 1 (by norm_num)
    rw [h]
  have hD2 : ramanujanTheta (-(q^2)) (-(q^3)) = A2 * A3 * E5 := by
    have h := theta_product_q q hq hq0 2 (by norm_num)
    rw [h]
  have hDne : D ≠ 0 := by
    dsimp only [D]
    rw [hD2]
    exact mul_ne_zero (mul_ne_zero hA2 hA3) hE5
  have hUD : U * D = ramanujanTheta (-(q^1)) (-(q^4)) := by
    dsimp only [U, D]
    rw [hD2, hD1]
    field_simp [hA2, hA3]
  have hE : E = M * E5 := by
    dsimp only [M]
    exact (div_mul_cancel₀ E hE5).symm
  have hD : D = S2^2 * S3^2 * E5 := by
    dsimp only [D]
    rw [hD2, ← hS2, ← hS3]
  have hM : M = (S1 * S2 * S3 * S4)^2 := by
    have hP5ne : P5 ≠ 0 := by
      intro h
      have h0 : P5^2 = 0 := by rw [h]; ring
      rw [hP5] at h0
      exact hE5 h0
    dsimp only [M]
    rw [← hP, ← hP5, ← div_pow, hP_eq]
    rw [show S1 * S2 * S3 * S4 * P5 / P5 = S1 * S2 * S3 * S4 by
      exact mul_div_cancel_right₀ (S1 * S2 * S3 * S4) hP5ne]
  have hPne : P ≠ 0 := by
    intro h
    have h0 : P^2 = 0 := by rw [h]; ring
    rw [hP] at h0
    dsimp only [E] at h0
    rw [RNotes.eulerFunction] at h0
    exact (RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one q q hq hq) h0
  have hEne : E ≠ 0 := by
    intro h
    have h0 : P^2 = 0 := by rw [hP, h]
    exact (pow_ne_zero 2 hPne) h0
  have hQaQb : Qa * Qb = 1 / M := by
    have h : E * Qa * Qb = E5 := E_Qa_Qb q hq
    have hMne : M ≠ 0 := by
      intro hz
      have h0 : E = 0 := by rw [hE, hz, zero_mul]
      exact hEne h0
    have h2 : M * Qa * Qb = 1 := by
      rw [hE] at h
      have h' := congrArg (fun z : ℂ => z / E5) h
      field_simp [hE5] at h'
      ring_nf at h'
      exact h'
    rw [eq_div_iff hMne]
    rw [mul_comm (Qa * Qb) M, ← mul_assoc]
    exact h2
  -- The rotation identity [Aβ] at x.
  have hx0 : x ≠ 0 := by
    dsimp only [x]; exact Complex.exp_ne_zero _
  have hx5 : x^5 = q := by
    dsimp only [x, q]
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  have hAgen : ∀ y : ℂ, ‖y‖ < 1 → y^5 = q → y ≠ 0 →
      1 - β * y * U = ch1QuadraticProduct y alpha 1 1 * RNotes.eulerFunction y / D := by
    intro y hy hyq hy0
    rw [show β = beta from rfl]
    have hdisc := theta_dissection_beta_x y hy hy0
    rw [hyq] at hdisc
    have hUD' : U * ramanujanTheta (-(q^2)) (-(q^3)) = ramanujanTheta (-(q^1)) (-(q^4)) := hUD
    rw [eq_div_iff hDne]
    dsimp only [D]
    rw [← hdisc]
    rw [sub_mul, one_mul]
    rw [show beta * y * U * ramanujanTheta (-(q^2)) (-(q^3)) =
        beta * y * (U * ramanujanTheta (-(q^2)) (-(q^3))) by ring, hUD']
    ring
  have hA : 1 - β * x * U = Qax * Ex / D := by
    have h := hAgen x hx hx5 hx0
    dsimp only [Qax, Ex]
    exact h
  -- [0] at z = x.
  have hzero : Ex * Qax * Qbx = E := by
    have h := E_Qa_Qb x hx
    dsimp only [Ex, Qax, Qbx, E]
    rwa [hx5] at h
  have hQbx : Qbx ≠ 0 := by
    intro h
    have h0 : Ex * Qax * Qbx = 0 := by rw [h]; ring
    rw [hzero] at h0
    exact hEne h0
  have hQaxEx : Qax * Ex = E / Qbx := by
    rw [eq_div_iff hQbx]
    rw [show Qax * Ex * Qbx = Ex * Qax * Qbx by ring]
    exact hzero
  -- Step C: the final collapse.
  have hP5ne : P5 ≠ 0 := by
    intro h
    have h0 : P5^2 = 0 := by rw [h]; ring
    rw [hP5] at h0
    exact hE5 h0
  have hS1ne : S1 ≠ 0 := by
    intro h
    have h0 : S1^2 = 0 := by rw [h]; ring
    rw [hS1] at h0
    exact hA1 h0
  have hS2ne : S2 ≠ 0 := by
    intro h
    have h0 : S2^2 = 0 := by rw [h]; ring
    rw [hS2] at h0
    exact hA2 h0
  have hS3ne : S3 ≠ 0 := by
    intro h
    have h0 : S3^2 = 0 := by rw [h]; ring
    rw [hS3] at h0
    exact hA3 h0
  have hS4ne : S4 ≠ 0 := by
    intro h
    have h0 : S4^2 = 0 := by rw [h]; ring
    rw [hS4] at h0
    exact hA4 h0
  have hWne : W ≠ 0 := by
    dsimp only [W]
    exact div_ne_zero (mul_ne_zero hS1ne hS4ne) (mul_ne_zero hS2ne hS3ne)
  have hcollapse : E / Qbx / (W * D) = P / (P5 * Qbx) := by
    rw [hE, hD, hM, hP_eq]
    dsimp only [W]
    field_simp [hS1ne, hS2ne, hS3ne, hS4ne, hP5ne, hQbx]
  have hmain : 1/s - β*s = Complex.exp (-t/10) * P / (P5 * Qbx) := by
    have hA' : Qax * Ex = D * (1 - β*x*U) := by
      rw [hA]
      field_simp [hDne]
    have hL : 1/s - β*s = Complex.exp (-t/10) * (Qax * Ex / (W * D)) := by
      rw [hs]
      have hexp : Complex.exp (-t/10) = (Complex.exp (t/10))⁻¹ := by
        rw [← Complex.exp_neg]; congr 1; ring
      rw [hexp]
      field_simp [hWne, hDne, Complex.exp_ne_zero (t/10)]
      rw [show (Complex.exp (t/10))^2 = x by
        rw [← Complex.exp_nat_mul]; congr 1; ring]
      rw [hWU, hA']
      ring
    rw [hL, hQaxEx, hcollapse]
    ring
  -- match the goal
  have hgoal : (((1 / (ch1SqrtR (t))) ^ 1) - (((((1 + Real.sqrt 5) / 2 : ℝ) : ℂ) * (ch1SqrtR (t))) ^ 1)) = ((((Complex.exp ((((-t) * 1) / 10))) * (ch1SqrtPoch ((Complex.exp (t))) ((Complex.exp (t))))) / (ch1SqrtPoch (((Complex.exp (t)) ^ 5)) (((Complex.exp (t)) ^ 5)))) / ((ch1QuadraticProduct ((Complex.exp ((t / 5)))) ((((1 + Real.sqrt 5) / 2 : ℝ) : ℂ)) (1) (1)) ^ 1)) := by
    have h := hmain
    have hβval : beta = ((1/2 + Real.sqrt 5 * (1/2) : ℝ) : ℂ) := by
      rw [show beta = (((1 + Real.sqrt 5) / 2 : ℝ) : ℂ) from rfl]
      congr 1
      ring
    dsimp only [s, P, P5, Qbx, β, q, x] at h ⊢
    rw [show (-t) * 1 / 10 = -(t/10) by ring]
    simp only [pow_one]
    rw [h, hβval]
    ring
  exact hgoal
