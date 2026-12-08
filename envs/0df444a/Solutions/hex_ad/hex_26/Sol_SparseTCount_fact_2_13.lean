-- Prove2me | solution 1 for SparseTCount.fact_2_13
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T23:11:46.111425+00:00
-- url     : https://prove2.me/submissions/308755ab-72c5-4e7b-9ca2-690a7e0185c7

import Mathlib

namespace Sol

lemma pow_le_choose' : ∀ r N : ℕ, r ≤ N → N ^ r ≤ r ^ r * N.choose r := by
  intro r
  induction r with
  | zero => intro N _; simp
  | succ r ih =>
    intro N hN
    obtain ⟨N, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    have hrN : r ≤ N := by omega
    have hch : (r + 1) * (N + 1).choose (r + 1) = (N + 1) * N.choose r := by
      rw [mul_comm, ← Nat.add_one_mul_choose_eq]
    have key : (N + 1) ^ r ≤ (r + 1) ^ r * N.choose r := by
      rcases Nat.eq_zero_or_pos r with h0 | hpos
      · subst h0; simp
      · have hrr : 0 < r ^ r := Nat.pow_pos hpos
        apply Nat.le_of_mul_le_mul_left _ hrr
        calc r ^ r * (N + 1) ^ r = (r * (N + 1)) ^ r := by rw [mul_pow]
          _ ≤ (N * (r + 1)) ^ r := Nat.pow_le_pow_left (by nlinarith) r
          _ = N ^ r * (r + 1) ^ r := by rw [mul_pow]
          _ ≤ r ^ r * N.choose r * (r + 1) ^ r := Nat.mul_le_mul_right _ (ih N hrN)
          _ = r ^ r * ((r + 1) ^ r * N.choose r) := by ring
    calc (N + 1) ^ (r + 1) = (N + 1) ^ r * (N + 1) := pow_succ _ _
      _ ≤ (r + 1) ^ r * N.choose r * (N + 1) := Nat.mul_le_mul_right _ key
      _ = (r + 1) ^ r * ((r + 1) * (N + 1).choose (r + 1)) := by rw [hch]; ring
      _ = (r + 1) ^ (r + 1) * (N + 1).choose (r + 1) := by ring

end Sol

theorem solution :
    ∃ C : ℝ, ∀ N r : ℕ, 1 ≤ r → r ≤ N →
      |Real.logb 2 (N.choose r) - r * Real.logb 2 ((N : ℝ) / r)| ≤ C * r := by
  refine ⟨2, ?_⟩
  intro N r hr hrN
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hx : (0 : ℝ) < (N : ℝ) / r := div_pos hN0 hr0
  have hc : (0 : ℝ) < (N.choose r : ℝ) := by exact_mod_cast Nat.choose_pos hrN
  have hlo : ((N : ℝ) / r) ^ r ≤ (N.choose r : ℝ) := by
    rw [div_pow, div_le_iff₀ (by positivity)]
    have := Sol.pow_le_choose' r N hrN
    have h2 : ((N ^ r : ℕ) : ℝ) ≤ ((r ^ r * N.choose r : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at h2
    linarith
  have hhi : (N.choose r : ℝ) ≤ ((N : ℝ) / r) ^ r * Real.exp r := by
    have h1 : (N.choose r : ℝ) ≤ (N : ℝ) ^ r / (r.factorial : ℝ) := Nat.choose_le_pow_div r N
    have h2 : (r : ℝ) ^ r / (r.factorial : ℝ) ≤ Real.exp r :=
      Real.pow_div_factorial_le_exp (r : ℝ) (Nat.cast_nonneg r) r
    have hf : (0 : ℝ) < (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
    have h3 : (N : ℝ) ^ r / (r.factorial : ℝ) =
        ((N : ℝ) / r) ^ r * ((r : ℝ) ^ r / (r.factorial : ℝ)) := by
      rw [div_pow]; field_simp
    rw [h3] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  have hl1 : (r : ℝ) * Real.log ((N : ℝ) / r) ≤ Real.log (N.choose r) := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) hlo
  have hl2 : Real.log (N.choose r) ≤ (r : ℝ) * Real.log ((N : ℝ) / r) + r := by
    have := Real.log_le_log hc hhi
    rwa [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_pow, Real.log_exp] at this
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2pos : (0 : ℝ) < Real.log 2 := by linarith
  have e : Real.logb 2 (N.choose r) - r * Real.logb 2 ((N : ℝ) / r) =
      (Real.log (N.choose r) - r * Real.log ((N : ℝ) / r)) / Real.log 2 := by
    unfold Real.logb; ring
  rw [e, abs_of_nonneg (div_nonneg (by linarith) hlog2pos.le), div_le_iff₀ hlog2pos]
  nlinarith
