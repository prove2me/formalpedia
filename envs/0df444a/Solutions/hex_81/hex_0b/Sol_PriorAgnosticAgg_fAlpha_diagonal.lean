-- Prove2me | solution 1 for PriorAgnosticAgg.fAlpha_diagonal
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T18:40:34.207325+00:00
-- url     : https://prove2.me/submissions/adc522c9-8890-481d-ad7e-d6b485d5adac

import Mathlib
import Definitions.hex_72.hex_9e.Def_PriorAgnosticAgg_fAlpha

namespace PriorAgnosticAgg

lemma fAlpha_diag_interior (α x : ℝ) (h0 : 0 < x) (h1 : x < 1) :
    fAlpha α x x = 1 / (1 + ((1 - x) / x) ^ (2 * α)) := by
  have ht : 0 < (1 - x) / x := div_pos (by linarith) h0
  unfold fAlpha
  rw [if_neg (by push_neg; constructor <;> intro <;> linarith),
    if_neg (by push_neg; exact ⟨h0, h0⟩), if_neg (by push_neg; exact ⟨h1, h1⟩),
    ← Real.rpow_add ht, two_mul]

theorem fAlpha_unanimous_iff (α : ℝ) :
    (∀ x ∈ Set.Icc (0:ℝ) 1, fAlpha α x x = x) ↔ α = 1 / 2 := by
  constructor
  · intro h
    have e := h (1/4) ⟨by norm_num, by norm_num⟩
    rw [fAlpha_diag_interior α (1/4) (by norm_num) (by norm_num)] at e
    have e3 : ((1 - 1/4) / (1/4) : ℝ) = 3 := by norm_num
    rw [e3] at e
    have hpos : 0 < (3:ℝ) ^ (2 * α) := Real.rpow_pos_of_pos (by norm_num) _
    have e' : (3:ℝ) ^ (2 * α) = (3:ℝ) ^ (1:ℝ) := by
      rw [Real.rpow_one]
      field_simp at e
      linarith
    have := le_antisymm ((Real.rpow_le_rpow_left_iff (by norm_num : (1:ℝ) < 3)).1 e'.le)
      ((Real.rpow_le_rpow_left_iff (by norm_num : (1:ℝ) < 3)).1 e'.ge)
    linarith
  · rintro rfl x hx
    rcases eq_or_lt_of_le hx.1 with h0 | h0
    · subst h0; unfold fAlpha; norm_num
    rcases eq_or_lt_of_le hx.2 with h1 | h1
    · subst h1; unfold fAlpha; norm_num
    rw [fAlpha_diag_interior _ x h0 h1, show (2 * (1/2:ℝ)) = 1 by norm_num, Real.rpow_one]
    field_simp
    ring

theorem fAlpha_extremizes_iff (α x : ℝ) (hx₀ : 1 / 2 < x) (hx₁ : x < 1) :
    x < fAlpha α x x ↔ 1 / 2 < α := by
  have h0 : 0 < x := by linarith
  set t := (1 - x) / x with ht
  have tpos : 0 < t := div_pos (by linarith) h0
  have tlt : t < 1 := by rw [ht, div_lt_one h0]; linarith
  have hx : x = 1 / (1 + t) := by rw [ht]; field_simp; ring
  rw [fAlpha_diag_interior α x h0 hx₁, ← ht]
  have hp : 0 < t ^ (2 * α) := Real.rpow_pos_of_pos tpos _
  have key : x < 1 / (1 + t ^ (2 * α)) ↔ t ^ (2 * α) < t ^ (1:ℝ) := by
    rw [Real.rpow_one]
    conv_lhs => rw [hx]
    rw [one_div_lt_one_div (by linarith) (by linarith)]
    constructor <;> intro h <;> linarith
  rw [key, Real.rpow_lt_rpow_left_iff_of_base_lt_one tpos tlt]
  constructor <;> intro h <;> linarith

theorem fAlpha_diagonal (α : ℝ) :
    ((∀ x ∈ Set.Icc (0:ℝ) 1, fAlpha α x x = x) ↔ α = 1 / 2) ∧
      (∀ x : ℝ, 1 / 2 < x → x < 1 → (x < fAlpha α x x ↔ 1 / 2 < α)) :=
  ⟨fAlpha_unanimous_iff α, fun x h₀ h₁ => fAlpha_extremizes_iff α x h₀ h₁⟩

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution (α : ℝ) :
    ((∀ x ∈ Set.Icc (0:ℝ) 1, fAlpha α x x = x) ↔ α = 1 / 2) ∧
      (∀ x : ℝ, 1 / 2 < x → x < 1 → (x < fAlpha α x x ↔ 1 / 2 < α)) :=
  PriorAgnosticAgg.fAlpha_diagonal α
