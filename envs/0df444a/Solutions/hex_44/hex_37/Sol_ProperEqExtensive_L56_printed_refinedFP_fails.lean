-- Prove2me | solution 1 for ProperEqExtensive.L56.printed_refinedFP_fails
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T03:34:28.813937+00:00
-- url     : https://prove2.me/submissions/3a33cae4-87fb-4a9d-9ba1-e0c7e55a43d4

import Mathlib
import Definitions.hex_4f.hex_8a.Def_ProperEqExtensive_Circuit

namespace ProperEqExtensive.RFP

open ProperEqExtensive

/-- `F(ε, x) = x + ε - x²`: gates x, ε, x·x, x+ε, (x+ε)-x·x. -/
def F : Circuit := ⟨2, [.input 1, .input 0, .mul 0 0, .add 0 1, .sub 3 2], [4]⟩

lemma F_out (u : ℕ → ℝ) : F.outVal u 0 = u 1 + u 0 - u 1 * u 1 := by
  simp [F, Circuit.outVal, Circuit.values, Gate.eval]

lemma F_shape : F.HasShape 2 1 := by
  refine ⟨⟨?_, ?_⟩, rfl, rfl⟩
  · intro i hi
    simp only [F, List.length_cons, List.length_nil] at hi
    interval_cases i <;> simp [F, Gate.args]
  · intro o ho; simp [F] at ho; subst ho; simp [F]

lemma fp_val (u : ℕ → ℝ) (e : ℝ) : F.outVal (Function.update u 0 e) 0 = u 1 + e - u 1 * u 1 := by
  rw [F_out]; simp [Function.update_of_ne (show (1:ℕ) ≠ 0 by norm_num)]

theorem main : ∃ F : Circuit, F.HasShape 2 1 ∧
    ∀ (δ ε ε' t : ℝ), 0 < ε → ε ≤ 1 → 0 < ε' → 0 < t →
      ¬ ∀ x : ℕ → ℝ, x 1 ∈ Set.Icc (0 : ℝ) 1 → ∃ x' : ℕ → ℝ,
        ¬ ((x 1 - F.outVal (Function.update x 0 ε) 0) ^ 2 ≤ ε' ^ 2) ∨
        ((∀ ε'' : ℝ, 0 < ε'' → ε'' < t → ∃ x'' : ℕ → ℝ, x'' 1 ∈ Set.Icc (0 : ℝ) 1 ∧
            F.outVal (Function.update x'' 0 ε'') 0 = x'' 1 ∧ (x' 1 - x'' 1) ^ 2 ≤ ε'' ^ 2) ∧
          (x 1 - x' 1) ^ 2 ≤ δ ^ 2) := by
  refine ⟨F, F_shape, fun δ ε ε' t hε hε1 hε' ht hall => ?_⟩
  set x : ℕ → ℝ := fun k => if k = 1 then Real.sqrt ε else 0 with hx
  have hx1 : x 1 = Real.sqrt ε := by simp [hx]
  have hxI : x 1 ∈ Set.Icc (0 : ℝ) 1 := by
    rw [hx1]; exact ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr hε1⟩
  obtain ⟨x', hx'⟩ := hall x hxI
  have hfp : (x 1 - F.outVal (Function.update x 0 ε) 0) ^ 2 ≤ ε' ^ 2 := by
    rw [fp_val, hx1, Real.mul_self_sqrt hε.le]; simp; positivity
  rcases hx' with h | ⟨href, -⟩
  · exact h hfp
  set s : ℝ := min (t / 2) (1 / 100) with hs
  have hs0 : 0 < s := lt_min (by linarith) (by norm_num)
  have hst : s < t := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hs1 : s ≤ 1 / 100 := min_le_right _ _
  obtain ⟨a, haI, hafp, ha⟩ := href s hs0 hst
  obtain ⟨b, hbI, hbfp, hb⟩ := href (s / 4) (by positivity) (by linarith)
  rw [fp_val] at hafp hbfp
  have ha2 : a 1 * a 1 = s := by linarith
  have hb2 : b 1 * b 1 = s / 4 := by linarith
  have hab : a 1 = 2 * b 1 := by
    have h0a := haI.1; have h0b := hbI.1
    nlinarith [sq_nonneg (a 1 - 2 * b 1), sq_nonneg (a 1 + 2 * b 1)]
  have h1 : |x' 1 - a 1| ≤ s := by
    have := (sq_le_sq.1 ha); rwa [abs_of_pos hs0] at this
  have h2 : |x' 1 - b 1| ≤ s / 4 := by
    have := (sq_le_sq.1 hb); rwa [abs_of_pos (by positivity : (0:ℝ) < s / 4)] at this
  have h3 : b 1 ≤ 5 * s / 4 := by
    obtain ⟨h1a, h1b⟩ := abs_le.1 h1
    obtain ⟨h2a, h2b⟩ := abs_le.1 h2
    linarith
  have hb0 := hbI.1
  nlinarith

end ProperEqExtensive.RFP

open ProperEqExtensive in
theorem solution : ∃ F : Circuit, F.HasShape 2 1 ∧
    ∀ (δ ε ε' t : ℝ), 0 < ε → ε ≤ 1 → 0 < ε' → 0 < t →
      ¬ ∀ x : ℕ → ℝ, x 1 ∈ Set.Icc (0 : ℝ) 1 → ∃ x' : ℕ → ℝ,
        ¬ ((x 1 - F.outVal (Function.update x 0 ε) 0) ^ 2 ≤ ε' ^ 2) ∨
        ((∀ ε'' : ℝ, 0 < ε'' → ε'' < t → ∃ x'' : ℕ → ℝ, x'' 1 ∈ Set.Icc (0 : ℝ) 1 ∧
            F.outVal (Function.update x'' 0 ε'') 0 = x'' 1 ∧ (x' 1 - x'' 1) ^ 2 ≤ ε'' ^ 2) ∧
          (x 1 - x' 1) ^ 2 ≤ δ ^ 2) :=
  ProperEqExtensive.RFP.main
