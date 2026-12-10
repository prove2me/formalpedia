-- Prove2me | solution 1 for Mata2024.Bridges.mixedCandidateIVT
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T18:10:17.953797+00:00
-- url     : https://prove2.me/submissions/1188df94-61b0-41d4-8e3b-52b1a4fafccd

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (M : Model P F) (α r β a : ℝ) (w : ℝ→ℝ)
    (hAff : ∀ p y, β*α-r*mixedSlope w p y =
      (1-p)*(β*α-r*mixedSlope w 0 y)+p*(β*α-r*mixedSlope w 1 y))
    (hlin : ∀ (T : Ω→WithTop ℝ≥0), (T = strictBelow (upper M a a) 0 ∨
      T = weakBelow (upper M a a) 0) → ∀ k l : ℝ,
      occupation P α (upper M a a) T
          (fun y => k*(β*α-r*mixedSlope w 0 y)+l*(β*α-r*mixedSlope w 1 y)) =
        k*occupation P α (upper M a a) T (fun y => β*α-r*mixedSlope w 0 y)+
        l*occupation P α (upper M a a) T (fun y => β*α-r*mixedSlope w 1 y))
    (h0 : mixedG M α r β a 0 w a ≤ 1) (h1 : 1 ≤ mixedG M α r β a 1 w a) :
    ∃ p ∈ Icc (0:ℝ) 1, mixedG M α r β a p w a = 1 := by
  let G (p : ℝ) := mixedG M α r β a p w a
  let A (i : ℝ) := occupation P α (upper M a a) (strictBelow (upper M a a) 0)
    (fun y => β*α-r*mixedSlope w i y)
  let B (i : ℝ) := occupation P α (upper M a a) (weakBelow (upper M a a) 0)
    (fun y => β*α-r*mixedSlope w i y)
  have he (p : ℝ) : G p = β-((1-p)*((1-p)*A 0+p*A 1)+p*((1-p)*B 0+p*B 1)) := by
    change β-((1-p)*occupation P α (upper M a a) (strictBelow (upper M a a) 0)
      (fun y => β*α-r*mixedSlope w p y)+p*occupation P α (upper M a a)
      (weakBelow (upper M a a) 0) (fun y => β*α-r*mixedSlope w p y)) = _
    rw [show (fun y => β*α-r*mixedSlope w p y) =
      fun y => (1-p)*(β*α-r*mixedSlope w 0 y)+p*(β*α-r*mixedSlope w 1 y) from funext (hAff p)]
    rw [hlin _ (Or.inl rfl),hlin _ (Or.inr rfl)]
  have hc : Continuous G := by
    rw [show G = _ from funext he]
    fun_prop
  have H := intermediate_value_Icc (show (0:ℝ) ≤ 1 by norm_num) hc.continuousOn
    (show (1:ℝ) ∈ Icc (G 0) (G 1) from ⟨h0,h1⟩)
  simpa only [mem_image] using H
