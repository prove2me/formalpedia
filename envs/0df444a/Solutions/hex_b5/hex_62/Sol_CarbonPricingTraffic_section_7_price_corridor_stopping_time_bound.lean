-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_price_corridor_stopping_time_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T06:14:08.787056+00:00
-- url     : https://prove2.me/submissions/839cbc70-7f3e-4528-9310-ca70c512052a

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_84.hex_e2.Thm_CarbonPricingTraffic_section_7_price_corridor_update_decay
import Theorems.hex_57.hex_0f.Thm_CarbonPricingTraffic_section_7_price_corridor_stopping_rule

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (lo hi : J → ℝ) (hlo : ∀ j, 0 ≤ lo j) (hlsb : ∀ j, lo j ≤ ls j ∧ ls j ≤ hi j)
    (hup : ∀ j, lo j < ls j → B j ≤ Inst.totalExt (Inst.constExt g) j xstar)
    (hdown : ∀ j, ls j < hi j → Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (κ : ℝ)
    (hκ : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) →
      ∑ j, (l j - ls j) * (Inst.totalExt (Inst.constExt g) j (xs l) -
        Inst.totalExt (Inst.constExt g) j xstar) ≤ -(κ * ∑ j, (l j - ls j) ^ 2))
    (α : ℝ) (hα : 0 < α) (hκ0 : 0 < κ) (hακ : α * κ ≤ 1)
    (hαC : α * (∑ j, ∑ ip, g j ip ^ 2) ^ 2 ≤ κ * μ ^ 2)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j)
    (hstep : ∀ k j, lam (k + 1) j = min (hi j) (max (lo j)
      (lam k j + α * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j)))) :
    ∀ ε > 0, ∀ n : ℕ,
      Real.log (4 * (∑ j, (lam 0 j - ls j) ^ 2) / ((1 - Real.sqrt (1 - α * κ)) ^ 2 * ε ^ 2)) ≤
          α * κ * n →
        Real.sqrt (∑ j, (lam n j - lam (n + 1) j) ^ 2) ≤ (1 - Real.sqrt (1 - α * κ)) * ε ∧
        Real.sqrt (∑ j, (lam n j - ls j) ^ 2) ≤ ε := by
  intro ε hε n hlog
  set q := Real.sqrt (1 - α * κ) with hq
  set D0 := ∑ j, (lam 0 j - ls j) ^ 2 with hD0
  have hακ0 : 0 < α * κ := mul_pos hα hκ0
  have hc : 0 ≤ 1 - α * κ := by linarith
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hq1 : q < 1 := by
    rw [hq, Real.sqrt_lt' one_pos]
    linarith
  have h1q : 0 < 1 - q := by linarith
  have hD0n : 0 ≤ D0 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  set R := (1 - q) * ε with hR
  have hRpos : 0 < R := mul_pos h1q hε
  -- the price update at step n decays geometrically
  have hdec := section_7_price_corridor_update_decay N τ μ hμ hsm g B xs hxs ls xstar hxstar lo hi
    hlo hlsb hup hdown κ hκ α hα hακ hαC lam h0 hstep n
  rw [← hq, ← hD0] at hdec
  -- (1 - ακ)^n ≤ exp(-ακ n)
  have hpow : (1 - α * κ) ^ n ≤ Real.exp (-(α * κ * n)) := by
    have h1 : 1 - α * κ ≤ Real.exp (-(α * κ)) := by
      have := Real.add_one_le_exp (-(α * κ))
      linarith
    calc (1 - α * κ) ^ n ≤ Real.exp (-(α * κ)) ^ n := pow_le_pow_left₀ hc h1 n
      _ = Real.exp (-(α * κ * n)) := by
          rw [← Real.exp_nat_mul]
          ring_nf
  -- 4 exp(-ακ n) D0 ≤ R²
  have hkey : 4 * (Real.exp (-(α * κ * n)) * D0) ≤ R ^ 2 := by
    rcases hD0n.eq_or_lt with h | h
    · rw [← h, mul_zero, mul_zero]
      exact sq_nonneg _
    · have hR2 : 0 < R ^ 2 := pow_pos hRpos 2
      have hpos : 0 < 4 * D0 / R ^ 2 := div_pos (by linarith) hR2
      have hlog' : Real.log (4 * D0 / R ^ 2) ≤ α * κ * n := by
        rw [hR, mul_pow]
        exact hlog
      have hx : 4 * D0 / R ^ 2 ≤ Real.exp (α * κ * n) :=
        calc 4 * D0 / R ^ 2 = Real.exp (Real.log (4 * D0 / R ^ 2)) := (Real.exp_log hpos).symm
          _ ≤ Real.exp (α * κ * n) := Real.exp_le_exp.mpr hlog'
      have hx2 : 4 * D0 ≤ Real.exp (α * κ * n) * R ^ 2 := (div_le_iff₀ hR2).mp hx
      have he : Real.exp (-(α * κ * n)) * Real.exp (α * κ * n) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have hepos : 0 < Real.exp (-(α * κ * n)) := Real.exp_pos _
      calc 4 * (Real.exp (-(α * κ * n)) * D0) = Real.exp (-(α * κ * n)) * (4 * D0) := by ring
        _ ≤ Real.exp (-(α * κ * n)) * (Real.exp (α * κ * n) * R ^ 2) :=
            mul_le_mul_of_nonneg_left hx2 hepos.le
        _ = R ^ 2 := by rw [← mul_assoc, he, one_mul]
  -- (2 q^n s0)^2 ≤ R^2
  have hsq : (2 * (q ^ n * Real.sqrt D0)) ^ 2 ≤ R ^ 2 := by
    have e1 : (q ^ n) ^ 2 = (1 - α * κ) ^ n := by
      rw [← pow_mul, mul_comm n 2, pow_mul, hq, Real.sq_sqrt hc]
    have e2 : Real.sqrt D0 ^ 2 = D0 := Real.sq_sqrt hD0n
    have : (2 * (q ^ n * Real.sqrt D0)) ^ 2 = 4 * ((1 - α * κ) ^ n * D0) := by
      rw [mul_pow, mul_pow, e1, e2]; ring
    rw [this]
    have := mul_le_mul_of_nonneg_right hpow hD0n
    linarith
  have hle2 : 2 * (q ^ n * Real.sqrt D0) ≤ R := by
    have hnn : 0 ≤ 2 * (q ^ n * Real.sqrt D0) :=
      mul_nonneg (by norm_num) (mul_nonneg (pow_nonneg hq0 n) (Real.sqrt_nonneg _))
    nlinarith
  have hfire : Real.sqrt (∑ j, (lam n j - lam (n + 1) j) ^ 2) ≤ R := by
    have h1 : (1 + q) * q ^ n * Real.sqrt D0 ≤ 2 * (q ^ n * Real.sqrt D0) := by
      have := mul_nonneg (pow_nonneg hq0 n) (Real.sqrt_nonneg D0)
      nlinarith
    linarith
  have hstop := section_7_price_corridor_stopping_rule N τ μ hμ hsm g B xs hxs ls xstar hxstar
    lo hi hlo hlsb hup hdown κ hκ α hα hκ0 hακ hαC lam h0 hstep ε hε
  exact ⟨hfire, hstop.1 n hfire⟩
