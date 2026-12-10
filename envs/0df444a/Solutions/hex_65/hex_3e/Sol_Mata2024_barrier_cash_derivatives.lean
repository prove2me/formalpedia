-- Prove2me | solution 1 for Mata2024.barrier_cash_derivatives
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T17:39:58.71582+00:00
-- url     : https://prove2.me/submissions/1346b7b9-8188-4786-b3c8-d6c8709b961c

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_5e.hex_2b.Thm_Mata2024_Bridges_barrierCashWidthDerivativeFromUnitMoment
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) (α b x : ℝ) (hα : 0 < α) (hb : 0 < b) :
  let den := 1 - nu M α b * nuX M α 0 b;
    0 < den ∧
    Tendsto (fun ε : ℝ => (VL M α x (b+ε)-VL M α x b)/ε) (𝓝[>] 0) (𝓝 (-nuX M α x b/den)) ∧
    Tendsto (fun ε : ℝ => (VR M α x (b+ε)-VR M α x b)/ε) (𝓝[>] 0) (𝓝 (-nuX M α x b*nu M α b/den)) := by
  let N : Noba2021.Model P F := ⟨M.X,M.γ,M.σ2,M.ν,M.levy,M.adapted,M.triplet,M.natural,M.rightContinuous⟩
  exact Mata2024.Bridges.barrierCashWidthDerivativeFromUnitMoment P F N hM.1 α hα x b hb
