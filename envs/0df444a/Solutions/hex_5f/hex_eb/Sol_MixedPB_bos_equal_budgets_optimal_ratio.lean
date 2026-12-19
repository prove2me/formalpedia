-- Prove2me | solution 1 for MixedPB.bos_equal_budgets_optimal_ratio
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T07:02:23.850433+00:00
-- url     : https://prove2.me/submissions/86109997-8440-4f8d-bda0-5650d85ee0af

import Theorems.hex_88.hex_24.Thm_MixedPB_bos_ratio_lower_bound_by_supporter_money

set_option autoImplicit false

open MixedPB

theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (β : ℝ) (hβ : 0 < β) (p : P)
    (hk : 0 < (supporters I p).card) :
    BOSAffordable I (fun _ => β) p
        (min 1 ((supporters I p).card * β / I.cost p)) (1 / (supporters I p).card) ∧
    ∀ α ρ, BOSAffordable I (fun _ => β) p α ρ →
      1 / ((supporters I p).card * min 1 ((supporters I p).card * β / I.cost p)) ≤ ρ / α := by
  set k : ℝ := ((supporters I p).card : ℝ) with hkdef
  have hk0 : 0 < k := by rw [hkdef]; exact_mod_cast hk
  have hc := I.cost_pos p
  set m : ℝ := min 1 (k * β / I.cost p) with hm
  have hm0 : 0 < m := lt_min one_pos (by positivity)
  refine ⟨⟨hm0, min_le_left _ _, by positivity, ?_⟩, fun α ρ h => ?_⟩
  · have hpay : m * (1 / k) * I.cost p ≤ β := by
      have h2 : m ≤ k * β / I.cost p := min_le_right _ _
      rw [le_div_iff₀ hc] at h2
      rw [mul_one_div, div_mul_eq_mul_div, div_le_iff₀ hk0]; linarith
    have : ∀ i ∈ supporters I p, min β (m * (1 / k) * I.cost p) = m * (1 / k) * I.cost p :=
      fun i _ => min_eq_right hpay
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, ← hkdef]
    field_simp
  · obtain ⟨-, -, hlb⟩ := bos_ratio_lower_bound_by_supporter_money I _ p α ρ h
    have hsum : ∑ i ∈ supporters I p, (fun _ => β) i = k * β := by
      simp [Finset.sum_const, nsmul_eq_mul, hkdef]
    rw [hsum] at hlb
    exact hlb
