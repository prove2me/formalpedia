-- Prove2me | solution 1 for Helfgott.etaTwo_dirichlet_approx_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-09T01:33:29.27369+00:00
-- url     : https://prove2.me/submissions/db03dc0a-5bd0-4858-814f-017519458f32

import Mathlib
open Real
open scoped BigOperators Classical

/-- Dirichlet on the real line, with the additional `k = 0` normalisation
(`2α = a/q + δ/x` exactly). -/
theorem exists_approx2_zero (α : ℝ) {x : ℝ} (hx : 0 < x) {Q : ℝ} (hQ : 1 ≤ Q) :
    ∃ (δ : ℝ) (a : ℤ) (q : ℕ),
      1 ≤ q ∧ IsCoprime a (q : ℤ) ∧ (q : ℝ) ≤ Q ∧
        |δ / x| ≤ 1 / ((q : ℝ) * Q) ∧ 2 * α = (a : ℝ) / (q : ℝ) + δ / x := by
  set n := ⌊Q⌋₊
  have hn : 0 < n := Nat.floor_pos.2 hQ
  obtain ⟨r, hr, hrden⟩ := Real.exists_rat_abs_sub_le_and_den_le (2 * α) hn
  have hq1 : 1 ≤ r.den := r.den_pos
  have hq0 : (0 : ℝ) < r.den := by exact_mod_cast hq1
  have hcast : (r : ℝ) = r.num / r.den := Rat.cast_def r
  refine ⟨x * (2 * α - r.num / r.den), r.num, r.den, hq1, ?_, ?_, ?_, ?_⟩
  · rw [Int.isCoprime_iff_gcd_eq_one]; exact r.reduced
  · exact le_trans (by exact_mod_cast hrden) (Nat.floor_le (by linarith))
  · rw [mul_div_cancel_left₀ _ hx.ne', ← hcast]
    refine hr.trans ?_
    apply one_div_le_one_div_of_le (by positivity)
    rw [mul_comm (r.den : ℝ)]
    exact mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one Q).le hq0.le
  · field_simp
    ring

theorem solution (z : ℝ) (hz : 0 < z) (Q : ℝ) (hQ : 1 ≤ Q)
    (α : AddCircle (1 : ℝ)) :
    ∃ (δ : ℝ) (a : ℤ) (q : ℕ),
      1 ≤ q ∧ IsCoprime a (q : ℤ) ∧ (q : ℝ) ≤ Q ∧
        |δ / z| ≤ 1 / ((q : ℝ) * Q) ∧
        α + α = (((a : ℝ) / (q : ℝ) + δ / z : ℝ) : AddCircle (1 : ℝ)) := by
  obtain ⟨θ, hθ⟩ := Quotient.exists_rep α
  rw [← hθ]
  obtain ⟨δ, a, q, hq1, hcop, hqQ, hδ, hcong⟩ := exists_approx2_zero θ hz hQ
  refine ⟨δ, a, q, hq1, hcop, hqQ, hδ, ?_⟩
  have h2 : (θ : AddCircle (1 : ℝ)) + θ = ((2 * θ : ℝ) : AddCircle (1 : ℝ)) := by
    rw [show (2 : ℝ) * θ = θ + θ by ring, AddCircle.coe_add]
  rw [← hcong]
  exact h2