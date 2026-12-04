-- Prove2me | solution 1 for QuantumLTF.Membership.Supplement.tomography_small_register_budget
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-03T22:38:32.044501+00:00
-- url     : https://prove2.me/submissions/32efbef6-9422-4144-96c7-b32f4675c5be

import Mathlib
set_option autoImplicit false
theorem solution
    (n s K : ℕ) (hn : 2 ≤ n) (hs : n ≤ 2^s)
    (ε C : ℝ) (hε : 0 < ε) (hε' : ε < 1) (hC : 0 < C)
    (hK : 2304*C*(n:ℝ)/ε^2 ≤ K) :
    let b := Nat.clog 2 n
    let τ := ε^2/1152
    1 ≤ b ∧ b ≤ s ∧ n ≤ 2^b ∧ 2^b < 2*n ∧
      0 < τ ∧ τ ≤ 1/2 ∧ C*(2:ℝ)^b/τ ≤ K ∧
      (11:ℝ)/12 ≤ 1-((2:ℝ)^b)⁻¹^100 := by
  intro b τ
  have hb : 1 ≤ b := Nat.clog_pos (by decide : 1 < 2) (by omega)
  have hbs : b ≤ s := Nat.clog_le_of_le_pow hs
  have hnb : n ≤ 2^b := Nat.le_pow_clog (by decide : 1 < 2) n
  have hpred : 2^b.pred < n := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) (by omega)
  have hb2 : 2^b < 2*n := by
    have he : b = b.pred.succ := (Nat.succ_pred_eq_of_pos hb).symm
    calc
      2^b = 2^b.pred * 2 := by rw [← Nat.pow_succ,← he]
      _ < 2*n := by omega
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hτ' : τ ≤ 1/2 := by dsimp [τ]; nlinarith
  have hCbound : C*(2:ℝ)^b/τ ≤ K := by
    have hb2R : (2:ℝ)^b ≤ 2*(n:ℝ) := by exact_mod_cast hb2.le
    calc
      _ ≤ C*(2*(n:ℝ))/τ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hb2R hC.le) hτ.le
      _ = 2304*C*(n:ℝ)/ε^2 := by dsimp [τ]; field_simp <;> ring
      _ ≤ _ := hK
  refine ⟨hb,hbs,hnb,hb2,hτ,hτ',hCbound,?_⟩
  have hd2 : (2:ℝ) ≤ (2:ℝ)^b := by exact_mod_cast hn.trans hnb
  have hbi : ((2:ℝ)^b)⁻¹ ≤ (2:ℝ)⁻¹ :=
    inv_anti₀ (by norm_num) hd2
  have hh : ((2:ℝ)^b)⁻¹^100 ≤ ((2:ℝ)⁻¹)^100 :=
    pow_le_pow_left₀ (by positivity) hbi 100
  have hh' : ((2:ℝ)⁻¹)^100 ≤ 1/12 := by norm_num
  linarith [hh.trans hh']
