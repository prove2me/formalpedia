-- Prove2me | solution 1 for QuantumLTF.Membership.Supplement.pre_orientation_quantum_gate_budget
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-09T01:05:25.41572+00:00
-- url     : https://prove2.me/submissions/e1ecf48a-e9aa-41b5-bd4e-a3f5c58b43ba

import Mathlib

set_option autoImplicit false
set_option linter.all false

theorem solution (C : ℝ) (hC : 0 < C) (k : ℕ) :
    ∃ C' : ℝ, 0 < C' ∧
      ∀ n : ℕ, 2 ≤ n → ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ m g : ℕ,
        let b := Nat.clog 2 n
        let τ := ε^2/1152
        (m:ℝ) ≤ C*(2:ℝ)^b/τ →
        (g:ℝ) ≤ C*(m:ℝ)*(b+1)^k*(1+Real.log (1/τ)) →
        (g:ℝ) ≤ C'*(n/ε^2)*(1+Real.log (1/ε))*Real.log n^k := by
  let c₁ := 3/Real.log 2
  let c₂ := 3+Real.log 1152
  have hc₁ : 0 < c₁ := div_pos (by norm_num) (Real.log_pos (by norm_num))
  have hc₂ : 0 < c₂ := by dsimp [c₂]; linarith [Real.log_nonneg (by norm_num : (1:ℝ) ≤ 1152)]
  refine ⟨2304*C^2*c₁^k*c₂,by positivity,?_⟩
  intro n hn ε hε he m g b τ hm hg
  have hnR : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hb : 1 ≤ b := Nat.clog_pos (by decide : 1 < 2) (by omega)
  have heq : b.pred.succ = b := Nat.succ_pred_eq_of_pos hb
  have hpred : 2^b.pred < n := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) (by omega)
  have hpredR : (2:ℝ)^b.pred < n := by exact_mod_cast hpred
  have h2b : (2:ℝ)^b ≤ 2*(n:ℝ) := by
    rw [← heq,pow_succ]
    linarith
  have hlog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : Real.log 2 ≤ Real.log (n:ℝ) := Real.log_le_log (by norm_num) hnR
  have hbR : (b:ℝ)+1 ≤ c₁*Real.log n := by
    have H := Real.log_lt_log (by positivity) hpredR
    rw [Real.log_pow] at H
    have hcast : ((b.pred:ℕ):ℝ)+1 = b := by exact_mod_cast heq
    unfold c₁
    rw [div_mul_eq_mul_div,le_div_iff₀ hlog₂]
    nlinarith
  have ht : 0 < τ := by dsimp [τ]; positivity
  have hm' : (m:ℝ) ≤ 2304*C*((n:ℝ)/ε^2) := calc
    _ ≤ C*(2:ℝ)^b/τ := hm
    _ ≤ C*(2*(n:ℝ))/τ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2b hC.le) ht.le
    _ = _ := by dsimp [τ]; field_simp; ring
  have hlogε : 0 ≤ Real.log (1/ε) := Real.log_nonneg ((le_div_iff₀ hε).mpr (by simpa using he.le))
  have hτ' : 1+Real.log (1/τ) ≤ c₂*(1+Real.log (1/ε)) := by
    have H : 1/τ = 1152*(1/ε)^2 := by dsimp [τ]; field_simp
    rw [H,Real.log_mul (by norm_num) (by positivity),Real.log_pow]
    dsimp [c₂]
    nlinarith [mul_nonneg (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 1152)) hlogε]
  have hPow := pow_le_pow_left₀ (by positivity : 0 ≤ (b:ℝ)+1) hbR k
  calc
    _ ≤ C*(m:ℝ)*((b:ℝ)+1)^k*(1+Real.log (1/τ)) := hg
    _ ≤ (C*(2304*C*((n:ℝ)/ε^2))*(c₁*Real.log n)^k)*(c₂*(1+Real.log (1/ε))) := by
      have hA := mul_le_mul_of_nonneg_left hm' hC.le
      have hB := mul_le_mul hA hPow (by positivity)
        (show 0 ≤ C*(2304*C*((n:ℝ)/ε^2)) by positivity)
      apply mul_le_mul hB hτ'
      · apply add_nonneg zero_le_one
        apply Real.log_nonneg
        apply (le_div_iff₀ ht).mpr
        dsimp [τ]
        nlinarith
      · positivity
    _ = _ := by rw [mul_pow]; ring
