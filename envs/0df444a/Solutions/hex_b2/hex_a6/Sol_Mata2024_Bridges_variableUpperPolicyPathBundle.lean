-- Prove2me | solution 1 for Mata2024.Bridges.variableUpperPolicyPathBundle
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T17:35:52.219401+00:00
-- url     : https://prove2.me/submissions/258747a6-cf64-46c8-accf-74fe6b42a2c4

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_1c.hex_89.Thm_Noba2021_Bridges_policyRegulatorStieltjes
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution (Y A B a : ℝ≥0 → ℝ) (ha : ∀ t, 0 ≤ a t)
    (hA : Monotone A) (hB : Monotone B) (hA0 : 0 ≤ A 0) (hB0 : 0 ≤ B 0)
    (hAr : ∀ t, ContinuousWithinAt A (Ici t) t)
    (hBr : ∀ t, ContinuousWithinAt B (Ici t) t)
    (hband : ∀ t, Y t - A t + B t ∈ Icc 0 (a t))
    (hμ : pathMeasure A {t : ℝ | 0 ≤ t ∧ Y t.toNNReal - A t.toNNReal + B t.toNNReal = a t.toNNReal}ᶜ = 0)
    (hν : pathMeasure B {t : ℝ | 0 ≤ t ∧ Y t.toNNReal - A t.toNNReal + B t.toNNReal = 0}ᶜ = 0)
    (hm : pathMeasure A ⟂ₘ pathMeasure B) :
    let y (t : ℝ) := if t < 0 then 0 else Y t.toNNReal
    ∃ U L : StieltjesFunction ℝ, (∀ t < 0, U t = 0) ∧ (∀ t < 0, L t = 0) ∧
      (∀ t : ℝ≥0, U t = A t ∧ L t = B t) ∧
      (∀ t, y t - U t + L t ∈ Icc 0 (a t.toNNReal)) ∧
      U.measure {t | y t - U t + L t < a t.toNNReal} = 0 ∧
      L.measure {t | 0 < y t - U t + L t} = 0 ∧ U.measure ⟂ₘ L.measure := by
  dsimp only
  obtain ⟨U,hU0,hU,hUm⟩ := Noba2021.Bridges.policyRegulatorStieltjes A hA hA0 hAr
  obtain ⟨L,hL0,hL,hLm⟩ := Noba2021.Bridges.policyRegulatorStieltjes B hB hB0 hBr
  have he (t : ℝ) (ht : 0 ≤ t) :
      (if t < 0 then 0 else Y t.toNNReal) - U t + L t =
      Y t.toNNReal - A t.toNNReal + B t.toNNReal := by
    have hu := hU t.toNNReal
    have hl := hL t.toNNReal
    rw [Real.coe_toNNReal t ht] at hu hl
    rw [if_neg ht.not_gt, hu, hl]
  refine ⟨U,L,hU0,hL0,fun t => ⟨hU t,hL t⟩,?_,?_,?_,by rwa [hUm,hLm]⟩
  · intro t
    by_cases ht : t < 0
    · simpa [if_pos ht,hU0 t ht,hL0 t ht] using ha t.toNNReal
    · rw [he t (le_of_not_gt ht)]
      exact hband _
  · rw [hUm]
    refine measure_mono_null ?_ hμ
    intro t ht b
    exact (ne_of_lt ht) ((he t b.1).trans b.2)
  · rw [hLm]
    refine measure_mono_null ?_ hν
    intro t ht b
    exact (ne_of_gt ht) ((he t b.1).trans b.2)
