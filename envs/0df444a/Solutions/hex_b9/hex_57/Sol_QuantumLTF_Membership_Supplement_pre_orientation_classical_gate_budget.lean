-- Prove2me | solution 1 for QuantumLTF.Membership.Supplement.pre_orientation_classical_gate_budget
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-09T11:25:53.276425+00:00
-- url     : https://prove2.me/submissions/b8b4d879-f132-4151-8ac2-35121edaf6e9

import Mathlib

set_option autoImplicit false
set_option linter.all false

theorem solution (C : ℝ) (hC : 0 < C) (k : ℕ) :
    ∃ C' : ℝ, 0 < C' ∧ ∃ k' : ℕ,
      ∀ (n a d S : ℕ) (ε : ℝ), 2 ≤ n → 0 < ε → ε < 1 → 1 ≤ d → d ≤ 2*n →
        let D := (d:ℝ)/(ε^2/1152)
        (S:ℝ) ≤ C*D^k → (a:ℝ) ≤ C*(1+Real.log D)^k →
        (((1+S + (2*(16*(2*a+n+2)+6)*(n*(a+2)*(a+2)) + 3*(n*(a+1)))) : ℕ):ℝ) +
          (((128*(n+a+34)^4+1)*3+3+19*(a+2)*n : ℕ):ℝ) ≤ C'*((n:ℝ)/ε)^k' := by
  let A := 2+C*(2304:ℝ)^k
  have ha : 1 ≤ A := by
    have H : 0 ≤ C*(2304:ℝ)^k := by positivity
    dsimp [A]
    linarith
  refine ⟨10^12*A^4,by positivity,4*(2*k+1),?_⟩
  intro n a d S ε hn hε hε' hd hdn D hS hA
  let X := (n:ℝ)/ε
  let Z := A*X^(2*k+1)
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hdR : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hnn : (n:ℝ) ≤ X :=
    (le_div_iff₀ hε).mpr (mul_le_of_le_one_right (by positivity) hε'.le)
  have hx : 1 ≤ X := hnR.trans hnn
  have hd1 : 1 ≤ D := by
    dsimp [D]
    have Hp : ε^2 ≤ 1 := by nlinarith
    exact (le_div_iff₀ (by positivity)).mpr (by nlinarith)
  have hd2 : D ≤ 2304*X^2 := by
    have Hdn : (d:ℝ) ≤ 2*(n:ℝ) := by exact_mod_cast hdn
    have Hn : (n:ℝ) ≤ (n:ℝ)^2 := by nlinarith
    have E : D = 1152*(d:ℝ)/ε^2 := by dsimp [D]; ring
    rw [E,show X^2 = (n:ℝ)^2/ε^2 by simp [X,div_pow]]
    rw [← mul_div_assoc]
    exact (div_le_div_iff_of_pos_right (show 0 < ε^2 by positivity)).mpr (by linarith)
  have hLog : 1+Real.log D ≤ D := by linarith [Real.log_le_sub_one_of_pos (show 0 < D by linarith)]
  have nonnegLog : 0 ≤ 1+Real.log D := by linarith [Real.log_nonneg hd1]
  have hBoth : C*D^k ≤ Z := by
    calc
      _ ≤ C*(2304*X^2)^k := by gcongr
      _ = (C*(2304:ℝ)^k)*X^(2*k) := by rw [mul_pow,pow_mul]; ring
      _ ≤ Z := by
        dsimp [Z]
        exact mul_le_mul (by dsimp [A]; linarith) (pow_le_pow_right₀ hx (by omega)) (by positivity) (by linarith)
  have hSZ := hS.trans hBoth
  have haZ : (a:ℝ) ≤ Z := (hA.trans (by gcongr)).trans hBoth
  have hnZ : (n:ℝ) ≤ Z := hnn.trans (by
    calc
      _ ≤ X^(2*k+1) := by simpa only [pow_one] using (pow_le_pow_right₀ hx (show 1 ≤ 2*k+1 by omega))
      _ ≤ _ := le_mul_of_one_le_left (by positivity) ha)
  have hZ : 1 ≤ Z := hnR.trans hnZ
  push_cast
  calc
    _ ≤ 1+Z+(2*(16*(2*Z+Z+2)+6)*(Z*(Z+2)*(Z+2))+3*(Z*(Z+1))) +
        ((128*(Z+Z+34)^4+1)*3+3+19*(Z+2)*Z) := by gcongr
    _ ≤ 10^12*Z^4 := by
      have h0 := pow_le_pow_right₀ hZ (show 0 ≤ 4 by decide)
      have h1 := pow_le_pow_right₀ hZ (show 1 ≤ 4 by decide)
      have h2 := pow_le_pow_right₀ hZ (show 2 ≤ 4 by decide)
      have h3 := pow_le_pow_right₀ hZ (show 3 ≤ 4 by decide)
      simp only [pow_zero,pow_one] at h0 h1
      linarith
    _ = _ := by dsimp [Z,X]; rw [mul_pow, mul_comm 4, pow_mul]; ring
