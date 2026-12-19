-- Prove2me | solution 1 for MixedPB.bos_unit_cost_equal_budgets_selects_max_support
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T06:59:56.646064+00:00
-- url     : https://prove2.me/submissions/b5fb0bc8-4d0c-42de-abf7-1f1cf2cda925

import Theorems.hex_88.hex_24.Thm_MixedPB_bos_ratio_lower_bound_by_supporter_money

set_option autoImplicit false

namespace MixedPB
namespace BOSUnitMaxSup

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

/-- With unit costs and equal budgets `β`, a project with `k > 0` supporters is
`(min 1 (kβ), 1/k)`-affordable: each supporter pays `min 1 (kβ) / k ≤ β`. -/
lemma cert (I : Instance n P) (β : ℝ) (hβ : 0 < β) (hunit : ∀ r, I.cost r = 1) (q : P)
    (hk : 0 < ((supporters I q).card : ℝ)) :
    BOSAffordable I (fun _ => β) q (min 1 (((supporters I q).card : ℝ) * β))
      (1 / (supporters I q).card) := by
  set k : ℝ := ((supporters I q).card : ℝ) with hkdef
  set m : ℝ := min 1 (k * β) with hm
  have hm0 : 0 < m := lt_min one_pos (mul_pos hk hβ)
  refine ⟨hm0, min_le_left _ _, by positivity, ?_⟩
  rw [hunit q, mul_one, mul_one]
  have hpay : m * (1 / k) ≤ β := by
    have h2 : m ≤ k * β := min_le_right _ _
    rw [mul_one_div, div_le_iff₀ hk]; linarith
  have : ∀ i ∈ supporters I q, min β (m * (1 / k)) = m * (1 / k) := fun i _ => min_eq_right hpay
  rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, ← hkdef]
  field_simp

end BOSUnitMaxSup
end MixedPB

open MixedPB MixedPB.BOSUnitMaxSup in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (B : ℝ) (S : Finset P) (β : ℝ) (hβ : 0 < β)
    (hunit : ∀ r, I.cost r = 1) (p : P) (α ρ : ℝ)
    (hbos : BOSAffordable I (fun _ => β) p α ρ)
    (hmin : ∀ r α' ρ', AffordableAt I B S r → BOSAffordable I (fun _ => β) r α' ρ' →
      ρ / α ≤ ρ' / α') :
    ∀ q, AffordableAt I B S q → (supporters I q).card ≤ (supporters I p).card := by
  intro q hq
  set kp : ℝ := ((supporters I p).card : ℝ) with hkp
  set kq : ℝ := ((supporters I q).card : ℝ) with hkq
  obtain ⟨hpos, -, hlb⟩ := bos_ratio_lower_bound_by_supporter_money I _ p α ρ hbos
  have hsum : ∑ i ∈ supporters I p, (fun _ => β) i = kp * β := by
    simp [Finset.sum_const, nsmul_eq_mul, hkp]
  rw [hsum] at hpos hlb
  rw [hunit p, div_one, ← hkp] at hlb
  have hkp0 : 0 < kp := by
    by_contra h; push Not at h
    have : kp * β ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h hβ.le
    linarith
  rcases Nat.eq_zero_or_pos (supporters I q).card with h0 | hpos'
  · rw [h0]; exact Nat.zero_le _
  have hkq0 : 0 < kq := by rw [hkq]; exact_mod_cast hpos'
  have h := hmin q _ _ hq (cert I β hβ hunit q hkq0)
  rw [← hkq] at h
  -- 1/(kp·mp) ≤ ρ/α ≤ (1/kq)/mq = 1/(kq·mq)
  set mp := min 1 (kp * β) with hmp
  set mq := min 1 (kq * β) with hmq
  have hmp0 : 0 < mp := lt_min one_pos (mul_pos hkp0 hβ)
  have hmq0 : 0 < mq := lt_min one_pos (mul_pos hkq0 hβ)
  have hchain : 1 / (kp * mp) ≤ 1 / (kq * mq) := by
    have : 1 / kq / mq = 1 / (kq * mq) := by rw [div_div]
    linarith
  have hprod : kq * mq ≤ kp * mp := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)] at hchain; linarith
  -- k ↦ k · min 1 (kβ) is strictly increasing
  by_contra hlt
  push Not at hlt
  have hlt' : kp < kq := by rw [hkp, hkq]; exact_mod_cast hlt
  have hm : mp ≤ mq := min_le_min le_rfl (by nlinarith)
  have : kp * mp < kq * mq := by
    calc kp * mp < kq * mp := by nlinarith
      _ ≤ kq * mq := by nlinarith
  linarith
