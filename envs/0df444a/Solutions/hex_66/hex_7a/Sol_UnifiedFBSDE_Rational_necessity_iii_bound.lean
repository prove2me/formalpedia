-- Prove2me | solution 1 for UnifiedFBSDE.Rational.necessity_iii_bound
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T15:44:19.600629+00:00
-- url     : https://prove2.me/submissions/abb50968-b46b-45d6-94ae-26d35eda0f2b

import Mathlib
import Definitions.hex_89.hex_98.Def_UnifiedFBSDE_Rational_Setting

namespace UnifiedFBSDE.Rational

/-- For `y` on the same side of the pole as `h`, `1 − σ₃ y ≠ 0`. -/
theorem one_sub_ne_zero_of_lt' (c : Coeffs) (hσ : c.σ₃ ≠ 0) {y : ℝ} (hy : y < 1 / c.σ₃) :
    1 - c.σ₃ * y ≠ 0 := by
  have h3 : 1 - c.σ₃ * y = c.σ₃ * (1 / c.σ₃ - y) := by field_simp
  rw [h3]
  exact mul_ne_zero hσ (by linarith)

/-- `F` is continuous on any set strictly below the pole `1/σ₃`. -/
theorem continuousOn_F_of_lt' (c : Coeffs) (hσ : c.σ₃ ≠ 0) {s : Set ℝ}
    (hs : ∀ y ∈ s, y < 1 / c.σ₃) : ContinuousOn c.F s := by
  unfold Coeffs.F
  apply ContinuousOn.add (by fun_prop)
  apply ContinuousOn.div (by fun_prop) (by fun_prop)
  intro y hy
  exact one_sub_ne_zero_of_lt' c hσ (hs y hy)

end UnifiedFBSDE.Rational

open UnifiedFBSDE.Rational in
theorem solution (c : Coeffs) (h α₀ α₁ α₂ : ℝ) (hσ : c.σ₃ ≠ 0)
    (hh : h < 1 / c.σ₃) (hFh : 0 ≤ c.F h) (hdec : c.IsDecomp58 α₀ α₁ α₂) (hα₀ : 0 < α₀)
    (hnz : ∀ y : ℝ, h ≤ y → y < 1 / c.σ₃ → c.F y ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ y : ℝ, h ≤ y → y < 1 / c.σ₃ → ε * (1 / c.σ₃ - y)⁻¹ ≤ c.F y := by
  set a := 1 / c.σ₃
  set α₃ := c.b₂ - c.b₃ * c.σ₂ / c.σ₃
  -- F is positive on [h, a): a nonpositive value would give a zero by the IVT
  have hpos : ∀ y, h ≤ y → y < a → 0 < c.F y := by
    intro y hy hya
    by_contra hle
    push Not at hle
    have hcont : ContinuousOn c.F (Set.Icc h y) :=
      continuousOn_F_of_lt' c hσ (fun z hz => lt_of_le_of_lt hz.2 hya)
    obtain ⟨l, hl, hFl⟩ := intermediate_value_Icc' hy hcont ⟨hle, hFh⟩
    exact hnz l hl.1 (lt_of_le_of_lt hl.2 hya) hFl
  set g : ℝ → ℝ := fun y => α₀ + (a - y) * (α₁ + α₂ * y + α₃ * y ^ 2)
  have hgF : ∀ y, y < a → g y = (a - y) * c.F y := by
    intro y hya
    rw [hdec y (one_sub_ne_zero_of_lt' c hσ hya)]
    have : a - y ≠ 0 := by linarith
    change α₀ + (a - y) * (α₁ + α₂ * y + α₃ * y ^ 2) =
      (a - y) * (α₀ / (a - y) + α₁ + α₂ * y + α₃ * y ^ 2)
    field_simp
    ring
  have hgc : Continuous g := by fun_prop
  obtain ⟨y₀, hy₀, hmin⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr hh.le) hgc.continuousOn
  have hε : 0 < g y₀ := by
    rcases lt_or_eq_of_le hy₀.2 with hlt | heq
    · rw [hgF y₀ hlt]
      exact mul_pos (by linarith) (hpos y₀ hy₀.1 hlt)
    · rw [heq]; simp [g, hα₀]
  refine ⟨g y₀, hε, fun y hy hya => ?_⟩
  have hm : g y₀ ≤ g y := hmin ⟨hy, hya.le⟩
  rw [hgF y hya] at hm
  have hd : 0 < a - y := by linarith
  rw [← div_eq_mul_inv, div_le_iff₀ hd]
  linarith
