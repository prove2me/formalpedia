-- Prove2me | solution 1 for UnifiedFBSDE.Rational.necessity_iii_alpha0_neg
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T15:03:41.020483+00:00
-- url     : https://prove2.me/submissions/bd931b54-637a-400b-bac4-6f915b7229d3

import Mathlib
import Definitions.hex_89.hex_98.Def_UnifiedFBSDE_Rational_Setting

namespace UnifiedFBSDE.Rational

/-- For `y` on the same side of the pole as `h`, `1 − σ₃ y ≠ 0`. -/
theorem one_sub_ne_zero_of_lt (c : Coeffs) (hσ : c.σ₃ ≠ 0) {y : ℝ} (hy : y < 1 / c.σ₃) :
    1 - c.σ₃ * y ≠ 0 := by
  have h3 : 1 - c.σ₃ * y = c.σ₃ * (1 / c.σ₃ - y) := by field_simp
  rw [h3]
  exact mul_ne_zero hσ (by linarith)

/-- `F` is continuous on any set strictly below the pole `1/σ₃`. -/
theorem continuousOn_F_of_lt (c : Coeffs) (hσ : c.σ₃ ≠ 0) {s : Set ℝ}
    (hs : ∀ y ∈ s, y < 1 / c.σ₃) : ContinuousOn c.F s := by
  unfold Coeffs.F
  apply ContinuousOn.add (by fun_prop)
  apply ContinuousOn.div (by fun_prop) (by fun_prop)
  intro y hy
  exact one_sub_ne_zero_of_lt c hσ (hs y hy)

end UnifiedFBSDE.Rational

open UnifiedFBSDE.Rational in
theorem solution (c : Coeffs) (h α₀ α₁ α₂ : ℝ) (hσ : c.σ₃ ≠ 0)
    (hh : h < 1 / c.σ₃) (hFh : 0 ≤ c.F h) (hdec : c.IsDecomp58 α₀ α₁ α₂) (hα₀ : α₀ < 0) :
    ∃ l : ℝ, h ≤ l ∧ l < 1 / c.σ₃ ∧ c.F l = 0 := by
  set a := 1 / c.σ₃
  set α₃ := c.b₂ - c.b₃ * c.σ₂ / c.σ₃
  set B := |h| + |a|
  set M := |α₁| + |α₂| * B + |α₃| * B ^ 2
  have hM : 0 ≤ M := by positivity
  set d := -α₀ / (2 * (M + 1))
  have hd : 0 < d := div_pos (by linarith) (by linarith)
  set δ := min ((a - h) / 2) d
  have hδ : 0 < δ := lt_min (by linarith) hd
  have hδa : δ ≤ (a - h) / 2 := min_le_left _ _
  have hδd : δ ≤ d := min_le_right _ _
  set y₁ := a - δ
  have hy₁h : h ≤ y₁ := by simp only [y₁]; linarith
  have hy₁a : y₁ < a := by simp only [y₁]; linarith
  have hneg : c.F y₁ < 0 := by
    rw [hdec y₁ (one_sub_ne_zero_of_lt c hσ hy₁a)]
    have e : a - y₁ = δ := by simp only [y₁]; ring
    change α₀ / (a - y₁) + α₁ + α₂ * y₁ + α₃ * y₁ ^ 2 < 0
    rw [e]
    have hyB : |y₁| ≤ B := by
      rw [abs_le]
      constructor <;> simp only [B] <;>
        linarith [le_abs_self h, neg_abs_le h, le_abs_self a, neg_abs_le a]
    have hP : α₁ + α₂ * y₁ + α₃ * y₁ ^ 2 ≤ M := by
      have h1 : α₂ * y₁ ≤ |α₂| * B := by
        calc α₂ * y₁ ≤ |α₂ * y₁| := le_abs_self _
          _ = |α₂| * |y₁| := abs_mul _ _
          _ ≤ |α₂| * B := mul_le_mul_of_nonneg_left hyB (abs_nonneg _)
      have h2 : α₃ * y₁ ^ 2 ≤ |α₃| * B ^ 2 := by
        calc α₃ * y₁ ^ 2 ≤ |α₃ * y₁ ^ 2| := le_abs_self _
          _ = |α₃| * |y₁| ^ 2 := by rw [abs_mul, abs_pow]
          _ ≤ |α₃| * B ^ 2 := by
            apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
            exact pow_le_pow_left₀ (abs_nonneg _) hyB 2
      linarith [le_abs_self α₁]
    have hq : α₀ / δ ≤ α₀ / d := by
      rw [div_le_div_iff₀ hδ hd]; nlinarith
    have hqd : α₀ / d = -2 * (M + 1) := by
      have : M + 1 ≠ 0 := by linarith
      simp only [d]; field_simp [hα₀.ne]
    linarith
  have hcont : ContinuousOn c.F (Set.Icc h y₁) :=
    continuousOn_F_of_lt c hσ (fun y hy => lt_of_le_of_lt hy.2 hy₁a)
  obtain ⟨l, hl, hFl⟩ := intermediate_value_Icc' hy₁h hcont ⟨hneg.le, hFh⟩
  exact ⟨l, hl.1, lt_of_le_of_lt hl.2 hy₁a, hFl⟩
