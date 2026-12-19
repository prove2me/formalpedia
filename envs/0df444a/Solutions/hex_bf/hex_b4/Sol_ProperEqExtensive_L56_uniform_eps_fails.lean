-- Prove2me | solution 1 for ProperEqExtensive.L56.uniform_eps_fails
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T03:37:29.045015+00:00
-- url     : https://prove2.me/submissions/37b9d7b1-e0d9-4aaa-bb5c-4c4d58797e61

import Mathlib
import Definitions.hex_4f.hex_8a.Def_ProperEqExtensive_Circuit

namespace ProperEqExtensive.UEF

open ProperEqExtensive

/-- `F(ε, x) = x - ε·x`: gates x, ε, x·ε, x - x·ε. -/
def F : Circuit := ⟨2, [.input 1, .input 0, .mul 0 1, .sub 0 2], [3]⟩

lemma F_shape : F.HasShape 2 1 := by
  refine ⟨⟨?_, ?_⟩, rfl, rfl⟩
  · intro i hi
    simp only [F, List.length_cons, List.length_nil] at hi
    interval_cases i <;> simp [F, Gate.args]
  · intro o ho; simp [F] at ho; subst ho; simp [F]

lemma fp_val (u : ℕ → ℝ) (e : ℝ) : F.outVal (Function.update u 0 e) 0 = u 1 - u 1 * e := by
  simp [F, Circuit.outVal, Circuit.values, Gate.eval,
    Function.update_of_ne (show (1:ℕ) ≠ 0 by norm_num)]

theorem main : ∃ F : Circuit, F.HasShape 2 1 ∧ ∀ δ : ℝ, δ < 1 →
      ¬ ∃ ε₀ ε'₀ : ℝ, 0 < ε₀ ∧ 0 < ε'₀ ∧ ∀ ε ε' : ℝ, 0 < ε → ε ≤ ε₀ → 0 < ε' → ε' ≤ ε'₀ →
        ∀ x : ℕ → ℝ, x 1 ∈ Set.Icc (0 : ℝ) 1 → |F.outVal (Function.update x 0 ε) 0 - x 1| ≤ ε' →
          ∃ w : ℝ, (∀ η : ℝ, 0 < η → ∃ ε'' : ℝ, 0 < ε'' ∧ ε'' < η ∧ ∃ x'' : ℕ → ℝ,
              x'' 1 ∈ Set.Icc (0 : ℝ) 1 ∧ F.outVal (Function.update x'' 0 ε'') 0 = x'' 1 ∧
              |w - x'' 1| < η) ∧ |x 1 - w| ≤ δ := by
  refine ⟨F, F_shape, fun δ hδ ⟨ε₀, ε'₀, h0, h0', hall⟩ => ?_⟩
  set e := min ε₀ ε'₀ with he
  have he0 : 0 < e := lt_min h0 h0'
  set x : ℕ → ℝ := fun _ => 1 with hx
  obtain ⟨w, hw, hxw⟩ := hall e e he0 (min_le_left _ _) he0 (min_le_right _ _) x
    (by simp [hx]) (by rw [fp_val]; simp [hx, abs_of_pos he0])
  have hw0 : w = 0 := by
    by_contra hne
    have hpos : 0 < |w| := abs_pos.2 hne
    obtain ⟨e'', he'', -, x'', -, hfp, hlt⟩ := hw |w| hpos
    rw [fp_val] at hfp
    have : x'' 1 * e'' = 0 := by linarith
    have hz : x'' 1 = 0 := by
      rcases mul_eq_zero.1 this with h | h
      · exact h
      · exact absurd h he''.ne'
    rw [hz, sub_zero] at hlt
    exact lt_irrefl _ hlt
  rw [hw0] at hxw
  simp [hx] at hxw
  linarith

end ProperEqExtensive.UEF

open ProperEqExtensive in
theorem solution : ∃ F : Circuit, F.HasShape 2 1 ∧ ∀ δ : ℝ, δ < 1 →
      ¬ ∃ ε₀ ε'₀ : ℝ, 0 < ε₀ ∧ 0 < ε'₀ ∧ ∀ ε ε' : ℝ, 0 < ε → ε ≤ ε₀ → 0 < ε' → ε' ≤ ε'₀ →
        ∀ x : ℕ → ℝ, x 1 ∈ Set.Icc (0 : ℝ) 1 → |F.outVal (Function.update x 0 ε) 0 - x 1| ≤ ε' →
          ∃ w : ℝ, (∀ η : ℝ, 0 < η → ∃ ε'' : ℝ, 0 < ε'' ∧ ε'' < η ∧ ∃ x'' : ℕ → ℝ,
              x'' 1 ∈ Set.Icc (0 : ℝ) 1 ∧ F.outVal (Function.update x'' 0 ε'') 0 = x'' 1 ∧
              |w - x'' 1| < η) ∧ |x 1 - w| ≤ δ :=
  ProperEqExtensive.UEF.main
