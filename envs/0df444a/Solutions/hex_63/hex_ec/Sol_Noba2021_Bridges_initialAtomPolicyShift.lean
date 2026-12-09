-- Prove2me | solution 1 for Noba2021.Bridges.initialAtomPolicyShift
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T13:45:59.419736+00:00
-- url     : https://prove2.me/submissions/e57884b6-e55d-41f8-9ff5-b7d92ec10bcf

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_1c.hex_89.Thm_Noba2021_Bridges_policyRegulatorStieltjes
import Theorems.hex_ba.hex_48.Thm_Noba2021_Bridges_atomStieltjesBridge
import Mathlib
open MeasureTheory Set Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution (A : ℝ≥0 → ℝ) (hA : Monotone A) (hA0 : 0 ≤ A 0)
    (hAr : ∀ t, ContinuousWithinAt A (Ici t) t) (c : ℝ) (hc : 0 ≤ c) :
    pathMeasure (fun t => A t + c) = pathMeasure A + ENNReal.ofReal c • Measure.dirac (0:ℝ) := by
  obtain ⟨U,hU0,hU,hUm⟩ := Noba2021.Bridges.policyRegulatorStieltjes A hA hA0 hAr
  obtain ⟨S,hS0,hS,hSm⟩ := Noba2021.Bridges.policyRegulatorStieltjes
    (fun _ : ℝ≥0 => c) (fun _ _ _ => le_rfl) hc (fun _ => continuousWithinAt_const)
  have hSp (t : ℝ) (ht : 0 ≤ t) : S t = c := by
    have hh := hS t.toNNReal
    rwa [Real.coe_toNNReal t ht] at hh
  have hStep : S.measure = ENNReal.ofReal c • Measure.dirac (0:ℝ) := by
    apply Measure.ext_of_Ioc
    intro l r hlr
    rw [S.measure_Ioc,Measure.smul_apply,Measure.dirac_apply' _ measurableSet_Ioc]
    by_cases h₁ : l < 0
    · by_cases h₂ : 0 ≤ r
      · simp [hS0 l h₁,hSp r h₂,h₁,h₂]
      · simp [hS0 l h₁,hS0 r (lt_of_not_ge h₂),h₁,h₂]
    · have hp : 0 ≤ l := le_of_not_gt h₁
      simp [hSp l hp,hSp r (hp.trans hlr.le),h₁]
  have hZ (t : ℝ) (ht : t < 0) : (U+S) t = 0 := by
    change U t + S t = 0
    rw [hU0 t ht,hS0 t ht,add_zero]
  have hEq : (fun t : ℝ≥0 => (U+S) (t:ℝ)) = fun t => A t + c := by
    funext t
    change U (t:ℝ) + S (t:ℝ) = A t + c
    rw [hU t,hS t]
  have hp := (Noba2021.Bridges.atomStieltjesBridge (U+S) hZ).1
  rwa [hEq,StieltjesFunction.measure_add,hUm,hStep] at hp
