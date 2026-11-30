-- Prove2me | solution 1 for AvramDividend.Classical.exists_contDiff_two_log_on_Ici
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T14:29:19.604211+00:00
-- url     : https://prove2.me/submissions/83970a9b-40c4-43a1-83fd-3b77260ebc16

import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
open Set

theorem solution (a : ℝ) (ha : 0 < a) :
    ∃ f : ℝ → ℝ, ContDiff ℝ 2 f ∧ ∀ x : ℝ, a ≤ x → f x = Real.log x := by
  let c : ℝ → ℝ := fun x => Real.smoothTransition (2 * x / a - 1)
  let g : ℝ → ℝ := fun x => c x * x + (1 - c x) * a
  have hc : ContDiff ℝ 2 c :=
    Real.smoothTransition.contDiff.comp (by fun_prop)
  have hg : ContDiff ℝ 2 g :=
    (hc.mul contDiff_id).add ((contDiff_const.sub hc).mul contDiff_const)
  have hp (x : ℝ) : 0 < g x := by
    by_cases hx : x ≤ 0
    · have hz : 2 * x / a - 1 ≤ 0 := by
        have hd : 2 * x / a ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) ha.le
        linarith
      simp [g, c, Real.smoothTransition.zero_of_nonpos hz, ha]
    · have h₀ : 0 ≤ c x := Real.smoothTransition.nonneg _
      have h₁ : c x ≤ 1 := Real.smoothTransition.le_one _
      by_cases he : c x = 1
      · simpa [g, he] using lt_of_not_ge hx
      · exact add_pos_of_nonneg_of_pos
          (mul_nonneg h₀ (le_of_not_ge hx))
          (mul_pos (sub_pos.mpr (lt_of_le_of_ne h₁ he)) ha)
  refine ⟨Real.log ∘ g, hg.log (fun x => (hp x).ne'), ?_⟩
  intro x hx
  have h₁ : 2 ≤ 2 * x / a := (le_div_iff₀ ha).2 (by linarith)
  have he : c x = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  simp [Function.comp_def, g, he]
