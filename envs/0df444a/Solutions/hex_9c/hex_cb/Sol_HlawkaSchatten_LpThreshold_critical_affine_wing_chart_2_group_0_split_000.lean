-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_affine_wing_chart_2_group_0_split_000
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:33:36.422387+00:00
-- url     : https://prove2.me/submissions/b0f1bace-8d56-434e-8f8c-ac7b02064d98

import Theorems.hex_f0.hex_82.Thm_HlawkaSchatten_LpThreshold_critical_affine_wing_chart_2_group_0
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation

open scoped BigOperators
theorem solution :
    ∀ h τ t : ℝ, 3/50 ≤ h → h ≤ 2/11 → 13/100 ≤ τ → τ ≤ 89/400 → 0 ≤ t → t ≤ 1/2 →
      h≤τ → (87/1250)*(2-h)≤τ → ¬(6/53<h ∧ (1/10)*(2-h)<τ) →
      let q := Real.log 3/Real.log 2
      let p := 1/(q-1)
      let a := -239/500-(227/250)*τ+(3277/1000)*h
      let b := 213/500+(713/500)*τ-(3237/1000)*h
      let β : Fin 3 → ℝ := ![a,b,1-a-b]
      let u : Fin 3 → ℝ := ![1-h,1-τ,τ]
      let x := t*u 2/u 0
      let y := (1-t)*u 2/u 1
      0<β 2+β 0*x^(p+1)+β 1*y^(p+1)-|x^p+y^p-1|^q := by
  intro h τ t hlo hhi tlo thi ulo uhi hτ hlinear hcorner
  apply HlawkaSchatten.LpThreshold.critical_affine_wing_chart_2_group_0 h τ t <;> first | assumption | linarith
