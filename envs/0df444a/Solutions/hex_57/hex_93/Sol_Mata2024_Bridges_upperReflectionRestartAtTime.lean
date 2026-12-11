-- Prove2me | solution 1 for Mata2024.Bridges.upperReflectionRestartAtTime
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:51:50.455601+00:00
-- url     : https://prove2.me/submissions/7fc6efa6-9f40-4dba-8133-e13f1ba85b1a

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_fd.hex_53.Thm_Mata2024_Bridges_runningSupConcatenation
import Theorems.hex_6f.hex_a7.Thm_Noba2021_Bridges_cadlagCompactBound
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution (X : ℝ≥0→ℝ) (hX : IsCadlag X) (s : ℝ≥0) (b x : ℝ) :
    let U (v : ℝ) (p : ℝ≥0→ℝ) (t : ℝ≥0) :=
      b-(max (b-v) (LevyExtrema.SBA.runSup p t)-p t)
    ∀ t,U x X (s+t)=U (U x X s) (fun u => X (s+u)-X s) t := by
  dsimp only
  intro t
  let V (u : ℝ≥0) := X (s+u)-X s
  let T := LevyExtrema.SBA.runSup X s
  let Q := LevyExtrema.SBA.runSup V t
  obtain ⟨C,hC,h⟩ := Noba2021.Bridges.cadlagCompactBound X hX (s+t)
  have bd : BddAbove (X '' Icc 0 (s+t)) := ⟨C,fun _ ⟨u,hu,e⟩ => e ▸ (le_abs_self _).trans (h u hu.2)⟩
  have H := Mata2024.Bridges.runningSupConcatenation X s t bd
  rw [H,← max_assoc]
  let A := max (b-x) T
  have E' : max A (X s+Q)=X s+max (A-X s) Q := by
    rcases le_total A (X s+Q) with h|h
    · rw [max_eq_right h,max_eq_right (by linarith)]
    · rw [max_eq_left h,max_eq_left (by linarith)]
      ring
  change b-(max A (X s+Q)-X (s+t))=b-(max (b-(b-(A-X s))) Q-(X (s+t)-X s))
  rw [E',show b-(b-(A-X s))=A-X s by ring]
  ring
