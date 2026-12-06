-- Prove2me | solution 1 for MartOT.Abs.lemma_3_2
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:53:47.921619+00:00
-- url     : https://prove2.me/submissions/ac3a37cb-053e-4623-9d3a-81534e6427b4

import Theorems.hex_21.hex_7a.Thm_MartOT_HN_lemma_3_2
import Mathlib
import Definitions.hex_e0.hex_ac.Def_MartOT_Var_Setting
namespace MartOT.Abs

open MeasureTheory

theorem _root_.solution (k : ℕ) (hk : 0 < k) (Γ : Set (ℝ × ℝ))
    (hunc : ¬ {a : ℝ | (k : ℕ∞) ≤ {y : ℝ | (a, y) ∈ Γ}.encard}.Countable) :
    ∃ (a : ℝ) (b : Fin k → ℝ), StrictMono b ∧ (∀ i, (a, b i) ∈ Γ) ∧
      ∀ ε : ℝ, 0 < ε →
        (∃ a' : ℝ, a < a' ∧ ∃ b' : Fin k → ℝ, StrictMono b' ∧ (∀ i, (a', b' i) ∈ Γ) ∧
          |a - a'| < ε ∧ ∀ i, |b i - b' i| < ε) ∧
        (∃ a'' : ℝ, a'' < a ∧ ∃ b'' : Fin k → ℝ, StrictMono b'' ∧ (∀ i, (a'', b'' i) ∈ Γ) ∧
          |a - a''| < ε ∧ ∀ i, |b i - b'' i| < ε) := by
  exact (_root_.MartOT.HN.lemma_3_2 k hk Γ hunc)

end MartOT.Abs

