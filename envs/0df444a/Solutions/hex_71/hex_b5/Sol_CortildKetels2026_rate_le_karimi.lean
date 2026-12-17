-- Prove2me | solution 1 for CortildKetels2026.rate_le_karimi
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T09:10:22.892052+00:00
-- url     : https://prove2.me/submissions/b94e9ce3-a982-474b-a15e-28d28607968e

import Definitions.hex_c6.hex_75.Def_CortildKetels2026_Defs
import Mathlib
set_option autoImplicit false

set_option autoImplicit false

open scoped InnerProductSpace RealInnerProductSpace Gradient
open CortildKetels2026

namespace CortildKetels2026

theorem rate_le_karimi_arch (L μ γ : ℝ) (hμ : 0 < μ) (hμL : μ < L) (hγ : 0 < γ) (hγL : γ * L < 2) :
    gdRate L μ γ ≤ 1 - γ * μ * (2 - γ * L) ∧ 0 ≤ gdRate L μ γ ∧ gdRate L μ γ < 1 := by
  have hL : 0 < L := hμ.trans hμL
  set a := γ * L with ha
  have hgm : γ * μ = a * (μ / L) := by rw [ha]; field_simp
  set r := μ / L with hr
  have hr0 : 0 < r := div_pos hμ hL
  have hr1 : r < 1 := (div_lt_one hL).2 hμL
  have ha0 : 0 < a := mul_pos hγ hL
  unfold gdRate
  rw [← ha, hgm, ← hr]
  split_ifs with h1 h2
  · have har : a * r ≤ r := by nlinarith
    refine ⟨by nlinarith [mul_nonneg (mul_nonneg (mul_nonneg ha0.le ha0.le) hr0.le) (show 0 ≤ 1 - r by linarith)],
      by positivity, by nlinarith [mul_pos ha0 hr0, mul_pos (mul_pos ha0 hr0) (show 0 < 2 - a * r by linarith)]⟩
  · have h3 : 0 ≤ 2 - r - a := by linarith
    refine ⟨by nlinarith [mul_nonneg (mul_nonneg ha0.le hr0.le) (show 0 ≤ 1 - r by linarith)],
      by nlinarith [mul_nonneg (mul_nonneg ha0.le h3) (show 0 ≤ 1 - r by linarith)],
      by nlinarith [mul_pos ha0 hr0]⟩
  · refine ⟨by nlinarith [mul_nonneg (mul_nonneg ha0.le (show 0 ≤ 2 - a by linarith)) (show 0 ≤ 1 - r by linarith)],
      by positivity, by nlinarith [mul_pos ha0 (show 0 < 2 - a by linarith)]⟩

end CortildKetels2026

open scoped InnerProductSpace RealInnerProductSpace Gradient

set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open CortildKetels2026 in
theorem solution (L μ γ : ℝ) (hμ : 0 < μ) (hμL : μ < L) (hγ : 0 < γ) (hγL : γ * L < 2) :
    gdRate L μ γ ≤ 1 - γ * μ * (2 - γ * L) ∧ 0 ≤ gdRate L μ γ ∧ gdRate L μ γ < 1 := by
  apply CortildKetels2026.rate_le_karimi_arch <;> assumption
