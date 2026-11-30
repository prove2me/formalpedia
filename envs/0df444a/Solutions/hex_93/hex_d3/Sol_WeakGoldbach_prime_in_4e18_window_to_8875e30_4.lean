-- Prove2me | solution 4 for WeakGoldbach.prime_in_4e18_window_to_8875e30
-- status  : ACCEPTED   (prove)
-- author  : @domodus
-- created : 2026-11-29T12:17:22.743459+00:00
-- url     : https://prove2.me/submissions/8f888c82-9d74-4847-a274-39e3ca124f32

import Mathlib
import Theorems.hex_33.hex_6b.Thm_BroughanRH_schoenfeldPsi

theorem solution (x : ℕ)
    (hx : x ≤ 8875694145621773516800000000000 - 4 * 10 ^ 18) :
    ∃ p : ℕ, x < p ∧ p < x + 4 * 10 ^ 18 ∧ Nat.Prime p := by
  rcases Nat.lt_or_ge x 74 with h | h
  · exact ⟨79, by omega, by omega, by norm_num⟩
  by_contra hno
  push Not at hno
  set y : ℕ := x + 4 * 10 ^ 18 - 1 with hy
  have hxy : x ≤ y := by omega
  have hyle : y ≤ 8875694145621773516800000000000 := by omega
  have hth : Chebyshev.theta (y : ℝ) = Chebyshev.theta (x : ℝ) := by
    rw [Chebyshev.theta_eq_sum_Icc, Chebyshev.theta_eq_sum_Icc, Nat.floor_natCast, Nat.floor_natCast]
    symm
    apply Finset.sum_subset
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_Icc] at hp ⊢
      exact ⟨⟨hp.1.1, hp.1.2.trans (by omega)⟩, hp.2⟩
    · intro p hp hp'
      simp only [Finset.mem_filter, Finset.mem_Icc] at hp hp'
      have hpy := hp.1.2
      have hxp : x < p := by by_contra hc; exact hp' ⟨⟨Nat.zero_le _, by omega⟩, hp.2⟩
      exact absurd hp.2 (hno p hxp (by omega))
  have E : ∀ z : ℕ, 74 ≤ z → z ≤ 8875694145621773516800000000000 →
      Real.sqrt z ≤ 3 * 10 ^ 15 ∧ 0 ≤ Real.log z ∧ Real.log z ≤ 72 := by
    intro z h1 h2
    have hz : (z : ℝ) ≤ 8875694145621773516800000000000 := by exact_mod_cast h2
    have hz1 : (1 : ℝ) ≤ z := by exact_mod_cast (by omega : 1 ≤ z)
    refine ⟨?_, Real.log_nonneg hz1, ?_⟩
    · rw [Real.sqrt_le_left (by norm_num)]; linarith
    · have : Real.log z ≤ Real.log ((2 : ℝ) ^ 103) := Real.log_le_log (by linarith) (by norm_num; linarith)
      rw [Real.log_pow] at this
      have := Real.log_two_lt_d9
      push_cast at *; linarith
  have S : ∀ z : ℕ, 74 ≤ z → z ≤ 8875694145621773516800000000000 →
      |Chebyshev.psi (z : ℝ) - z| < 7 * 10 ^ 17 := by
    intro z h1 h2
    obtain ⟨a, b, c⟩ := E z h1 h2
    have hz : (74 : ℝ) ≤ z := by exact_mod_cast h1
    refine (BroughanRH.schoenfeldPsi z (by norm_num; linarith)).trans_le ?_
    rw [div_le_iff₀ (by positivity)]
    have hpi := Real.pi_gt_three
    calc √(z : ℝ) * Real.log z ^ 2 ≤ (3 * 10 ^ 15) * 72 ^ 2 :=
          mul_le_mul a (pow_le_pow_left₀ b c 2) (by positivity) (by norm_num)
      _ ≤ 7 * 10 ^ 17 * (8 * Real.pi) := by norm_num; linarith
  have hxle : x ≤ 8875694145621773516800000000000 := hxy.trans hyle
  have hA := abs_lt.1 (S x h hxle)
  have hB := abs_lt.1 (S y (by omega) hyle)
  obtain ⟨a, b, c⟩ := E y (by omega) hyle
  have hy1 : (1 : ℝ) ≤ y := by exact_mod_cast (by omega : 1 ≤ y)
  have h1 := (abs_le.1 (Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log hy1)).2
  have h2 : 2 * √(y : ℝ) * Real.log y ≤ 2 * (3 * 10 ^ 15) * 72 :=
    mul_le_mul (by linarith) c b (by norm_num)
  have h3 := Chebyshev.theta_le_psi (x : ℝ)
  have h4 : (y : ℝ) = x + 4 * 10 ^ 18 - 1 := by
    rw [hy, Nat.cast_sub (by omega)]; push_cast; ring
  linarith [hA.1, hA.2, hB.1, hB.2]
