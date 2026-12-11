-- Prove2me | solution 1 for Mata2024.Bridges.activeSwitchIndexMeasurable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:53:14.967037+00:00
-- url     : https://prove2.me/submissions/815cdda7-bbab-4a5d-bc11-f70f81aad101

import Theorems.hex_9a.hex_7c.Thm_Mata2024_Bridges_completedMAPEventCongruence
import Theorems.hex_ab.hex_3b.Thm_Mata2024_Bridges_switchEpochBracket
import Theorems.hex_32.hex_a4.Thm_Mata2024_Bridges_switchEpochStoppingTime
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E]
    [MeasurableSpace E] (S : SwitchingModel E Ω) (hS : IsMAP S)
    (i : E) (t : ℝ≥0) :
    Measurable[S.Fmap i t] (segmentIndex S t) := by
  apply @measurable_to_countable' ℕ Ω _ _ (S.Fmap i t)
  intro n
  let D (j : ℕ) := {ω : Ω | (epoch S j ω : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)}
  have hmD (j : ℕ) : MeasurableSet[S.Fmap i t] (D j) :=
    Mata2024.Bridges.switchEpochStoppingTime S hS i j t
  let B := D n ∩ (D (n+1))ᶜ
  have hB : MeasurableSet[S.Fmap i t] B := @MeasurableSet.inter _ (S.Fmap i t) _ _
    (hmD n) (MeasurableSpace.measurableSet_compl (S.Fmap i t) (D (n+1)) (hmD (n+1)))
  apply Mata2024.Bridges.completedMAPEventCongruence S hS i t _ B hB
  filter_upwards [Mata2024.Bridges.switchEpochBracket S hS i] with ω hw
  change segmentIndex S t ω = n ↔ _
  simpa only [B,D,mem_inter_iff,mem_compl_iff,mem_setOf_eq,WithTop.coe_le_coe,not_le] using hw.2.2.2.2 t n
