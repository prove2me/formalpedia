-- Prove2me | solution 1 for TwoChoicesSuffice.KOut.main_theorem
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-08T14:06:20.207287+00:00
-- url     : https://prove2.me/submissions/ee30809b-4f73-401e-b734-2559ebf5f6a6
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_64.hex_d3.Def_TwoChoicesSuffice_KOut_Sampling
import Theorems.hex_9c.hex_b0.Thm_TwoChoicesSuffice_KOut_theorem_10
import Theorems.hex_4d.hex_57.Thm_TwoChoicesSuffice_KOut_theorem_12

open scoped Classical

universe u

open TwoChoicesSuffice.KOut in
theorem solution :
    ∃ C : ℝ, 0 < C ∧ ∀ (V : Type u) [Fintype V] (G : SimpleGraph V) (k : ℕ), 2 ≤ k →
      kOutExpect G k (fun σ => (crossingCount G (prefixGraph G σ k) : ℝ)) ≤
        C * (Fintype.card V : ℝ) / (k : ℝ) := by
  refine ⟨1000, by norm_num, ?_⟩
  intro V _ G k hk
  by_cases hk2 : k = 2
  · subst hk2
    have h12 := TwoChoicesSuffice.KOut.theorem_12 G
    linarith
  · have hk3 : 3 ≤ k := by omega
    have h10 := TwoChoicesSuffice.KOut.theorem_10 G k hk3
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hkm2_pos : (0 : ℝ) < (k : ℝ) - 2 := by
      have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
      linarith
    have hn : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
    have hdiv : 6 * (Fintype.card V : ℝ) / ((k : ℝ) - 2) ≤
        1000 * (Fintype.card V : ℝ) / (k : ℝ) := by
      rw [div_le_div_iff₀ hkm2_pos hk_pos]
      have hk3r : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
      nlinarith
    exact le_trans h10 hdiv
