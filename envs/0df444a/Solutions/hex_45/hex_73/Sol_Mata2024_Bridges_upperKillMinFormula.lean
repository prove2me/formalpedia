-- Prove2me | solution 1 for Mata2024.Bridges.upperKillMinFormula
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:17:09.05797+00:00
-- url     : https://prove2.me/submissions/67afebd1-10ac-4d2f-87f6-e559a8bac7fa

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Theorems.hex_f6.hex_f8.Thm_Mata2024_Bridges_reflectedStartMinOfRawAndTop
import Theorems.hex_3a.hex_e3.Thm_Mata2024_Bridges_belowMinClocks
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (M : Model P F) (b x : ℝ) (hx : x ≤ b) (ω : Ω) :
    let R (t : ℝ≥0) (v : Ω) := x+M.X t v
    strictBelow (upper M b x) 0 ω =
        min (strictBelow R 0 ω) (strictBelow (upper M b b) 0 ω) ∧
    weakBelow (upper M b x) 0 ω =
        min (weakBelow R 0 ω) (weakBelow (upper M b b) 0 ω) := by
  have E : upper M b x = fun t v => min (x+M.X t v) (upper M b b t v) :=
    funext (fun t => funext (Mata2024.Bridges.reflectedStartMinOfRawAndTop M b x hx t))
  rw [E]
  exact Mata2024.Bridges.belowMinClocks (fun t v => x+M.X t v) (upper M b b) 0 ω
