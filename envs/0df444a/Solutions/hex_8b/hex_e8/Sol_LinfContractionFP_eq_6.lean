-- Prove2me | solution 1 for LinfContractionFP.eq_6
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-03T11:12:02.877635+00:00
-- url     : https://prove2.me/submissions/a1a39c76-34ef-4eaf-af98-db86cc2c3cb8

import Definitions.hex_93.hex_d0.Def_LinfContractionFP_Lbl
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open LinfContractionFP
open scoped Classical

theorem solution {κ : Type} [Fintype κ] (y : κ → Lbl) (F : κ → ℤ) (ℓ : κ → Lbl) :
    let Φ : (κ → ℤ) → ℝ := fun G =>
      (∑ i with y i = Lbl.hi, Real.sqrt 3 ^ (-(G i))) +
        ∑ i with y i = Lbl.lo, Real.sqrt 3 ^ (G i)
    let E : ℝ :=
      (∑ i with y i = Lbl.hi ∧ ℓ i = Lbl.lo, Real.sqrt 3 ^ (-(F i))) +
        ∑ i with y i = Lbl.lo ∧ ℓ i = Lbl.hi, Real.sqrt 3 ^ (F i)
    let F' : κ → ℤ := fun i => F i + (ℓ i).val
    (Φ F' = 1 / Real.sqrt 3 * (Φ F - E) + Real.sqrt 3 * E ∧
      Φ F' = 1 / Real.sqrt 3 * Φ F + (Real.sqrt 3 - 1 / Real.sqrt 3) * E) ∧
      ∀ B : ℝ, Φ F ≤ B → E ≤ B / 4 → Φ F' ≤ Real.sqrt 3 / 2 * B := by
  intro Φ E F'
  let s := Real.sqrt 3
  have hs : 0 < s := by dsimp [s]; positivity
  have hsq : s * s = 3 := Real.mul_self_sqrt (by norm_num)
  have hupdate : Φ F' = 1 / s * Φ F + (s - 1 / s) * E := by
    dsimp only [Φ, F', E]
    simp only [Finset.sum_filter, mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    change _ = _
    cases hy : y i <;> cases hl : ℓ i <;>
      simp [hy, hl, Lbl.val, neg_add, zpow_add₀ hs.ne', show Real.sqrt 3 = s from rfl, one_div] <;> ring
  refine ⟨⟨?_, hupdate⟩, ?_⟩
  · rw [hupdate]; ring
  · intro B hΦ hE
    have hinv : 1 / s = s / 3 := by apply (div_eq_iff hs.ne').2; linarith only [hsq]
    rw [hupdate, hinv]
    change s / 3 * Φ F + (s - s / 3) * E ≤ s / 2 * B
    calc
      _ ≤ s / 3 * B + (s - s / 3) * (B / 4) := by
        exact add_le_add (mul_le_mul_of_nonneg_left hΦ (by positivity))
          (mul_le_mul_of_nonneg_left hE (by linarith))
      _ = _ := by ring
