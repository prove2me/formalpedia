-- Prove2me | solution 1 for Mata2024.Bridges.switchBarrierValueMeasurable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:57:22.833547+00:00
-- url     : https://prove2.me/submissions/418c9d7c-663f-4e1c-a166-12520d75c55d

import Theorems.hex_d6.hex_f4.Thm_Mata2024_Bridges_switchBarrierValueSlopes
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : SwitchStanding S) (β : ℝ) (hβ : 1 < β)
    (b : E → ℝ) (hb : Barriers S b) (i : E) :
    LipschitzWith (1+β).toNNReal (fun x => Vb S β b x i) := by
  have ht : 0 ≤ 1+β := by linarith
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [Real.dist_eq,Real.coe_toNNReal _ ht]
  by_cases h : x ≤ y
  · have H := Mata2024.Bridges.switchBarrierValueSlopes S hS β hβ b hb i x y h
    rw [abs_sub_comm (Vb S β b x i) (Vb S β b y i),abs_of_nonneg H.1,abs_sub_comm x y,
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact H.2
  · have H := Mata2024.Bridges.switchBarrierValueSlopes S hS β hβ b hb i y x (le_of_not_ge h)
    rw [abs_of_nonneg H.1,abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge h))]
    exact H.2
