-- Prove2me | solution 1 for Mata2024.Bridges.upperPayoffNonnegativeCongr
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T15:48:56.315362+00:00
-- url     : https://prove2.me/submissions/1284e788-0b35-43bc-8175-0fb462691017

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (M : Model P F) (θ b x : ℝ)
    (u v : ℝ → ℝ) (h : EqOn u v (Ici 0)) :
    Hres M θ b u x = Hres M θ b v x := by
  unfold Hres occupation
  apply integral_congr_ae
  apply Eventually.of_forall
  intro ω
  apply setIntegral_congr_fun measurableSet_Ici
  intro t ht
  dsimp only
  split_ifs with hT
  · have hh : 0 ≤ upper M b x t.toNNReal ω := by
      by_contra! hneg
      have hle : strictBelow (upper M b x) 0 ω ≤ ((t.toNNReal : ℝ≥0):WithTop ℝ≥0) := by
        apply sInf_le
        exact ⟨t.toNNReal,hneg,rfl⟩
      exact hT.not_ge hle
    rw [h hh]
  · rfl
