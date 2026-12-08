-- Prove2me | solution 1 for Helfgott.etaStar_gap_delta_extract_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-08T16:22:32.019359+00:00
-- url     : https://prove2.me/submissions/9c7a28fc-6123-448d-b968-ebdba5139ab3

import Mathlib
open MeasureTheory

/-- Every element of `AddCircle 1` has a real rep `t` with `↑t = z` and `|t| = ‖z‖`. -/
theorem circle_rep {z : AddCircle (1 : ℝ)} :
    ∃ t : ℝ, (t : AddCircle (1 : ℝ)) = z ∧ |t| = ‖z‖ := by
  obtain ⟨t₀, ht₀⟩ : ∃ t₀ : ℝ, (t₀ : AddCircle (1 : ℝ)) = z := Quotient.exists_rep z
  let t : ℝ := t₀ - (round t₀ : ℝ)
  have h0 : ((round t₀ : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    rw [QuotientAddGroup.eq_zero_iff]
    exact ⟨round t₀, by simp⟩
  have htz : (t : AddCircle (1 : ℝ)) = z := by
    dsimp [t]
    rw [h0]
    simp
    exact ht₀
  have hrt : round t = 0 := by
    dsimp [t]
    rw [round_sub_intCast]
    ring
  have hnorm : |t| = ‖z‖ := by
    have hzt : ‖(t : AddCircle (1 : ℝ))‖ = ‖z‖ := by rw [htz]
    rw [← hzt]
    rw [AddCircle.norm_eq]
    simp [hrt]
  exact ⟨t, htz, hnorm⟩

/-- dist on AddCircle equals the norm of the difference. -/
theorem circle_dist {p : ℝ} [NeZero p] (α β : AddCircle p) : dist α β = ‖α - β‖ :=
  dist_eq_norm _ _

/-- **δ-extraction.** -/
theorem delta_extract' (x : ℝ) (hx : (49 : ℝ) * 10 ^ 25 ≤ x)
    (q : ℕ) (a : ℤ) (hq : 1 ≤ q) (α : AddCircle (1 : ℝ)) :
    ∃ δ : ℝ, |δ| = dist α (((a : ℝ) / (q : ℝ)) : AddCircle (1 : ℝ)) * (x / 49) ∧
      ((δ / (x / 49) : ℝ) : AddCircle (1 : ℝ)) =
        α - (((a : ℝ) / (q : ℝ)) : AddCircle (1 : ℝ)) := by
  set y : ℝ := x / 49 with hy
  have hy0 : 0 < y := by positivity
  set β : AddCircle (1 : ℝ) := α - (((a : ℝ) / (q : ℝ)) : AddCircle (1 : ℝ)) with hβ
  have hdn : dist α (((a : ℝ) / (q : ℝ)) : AddCircle (1 : ℝ)) = ‖β‖ := circle_dist _ _
  obtain ⟨t, ht, htn⟩ := circle_rep (z := β)
  refine ⟨t * y, ?_, ?_⟩
  · rw [abs_mul, htn, hdn, abs_of_pos hy0]
  · have hdiv : (t * y) / y = t := mul_div_cancel_right₀ t (ne_of_gt hy0)
    rw [hdiv, ht]

theorem solution (x : ℝ) (hx : (49 : ℝ) * 10 ^ 25 ≤ x)
    (q : ℕ) (a : ℤ) (hq : 1 ≤ q) (hqle : (q : ℝ) ≤ 300000)
    (α : AddCircle (1 : ℝ))
    (hlo : (600000 : ℝ) / (49 * (q : ℝ)) ≤
      dist α (((a : ℝ) / (q : ℝ)) : AddCircle (1 : ℝ)) * (x / 49))
    (hhi : dist α (((a : ℝ) / (q : ℝ)) : AddCircle (1 : ℝ)) * (x / 49) < 8 * 150000 / (q : ℝ)) :
    ∃ δ : ℝ, (((δ / (x / 49) : ℝ)) : AddCircle (1 : ℝ)) =
        α - (((a : ℝ) / (q : ℝ)) : AddCircle (1 : ℝ)) ∧
      (600000 : ℝ) / (49 * (q : ℝ)) ≤ |δ| ∧ |δ| < 8 * 150000 / (q : ℝ) := by
  obtain ⟨δ, habs, heq⟩ := delta_extract' x hx q a hq α
  refine ⟨δ, heq, ?_, ?_⟩
  · rw [habs]; exact hlo
  · rw [habs]; exact hhi
