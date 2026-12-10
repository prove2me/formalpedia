-- Prove2me | solution 1 for Mata2024.Bridges.downRegularDrawdownOrigin
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T15:37:40.78373+00:00
-- url     : https://prove2.me/submissions/f49473fe-3445-4047-b0cc-4e185fce377f

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (M : Model P F) (h : downRegular M) :
    ∀ᵐ ω ∂P, strictBelow (upper M 0 0) 0 ω = 0 := by
  filter_upwards [h] with ω hω
  apply le_antisymm _ bot_le
  change strictBelow (upper M 0 0) 0 ω ≤ 0
  rw [← hω]
  unfold strictBelow firstBelow
  apply sInf_le_sInf
  rintro z ⟨t,ht,htx,rfl⟩
  refine ⟨t,?_ ,rfl⟩
  simp only [upper,sub_self,zero_sub,Kyprianou.Ch03.reflectedSup,neg_lt_zero]
  linarith [le_max_left (0:ℝ) (LevyExtrema.SBA.runSup (fun t => M.X t ω) t)]
