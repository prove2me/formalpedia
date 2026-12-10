-- Prove2me | solution 1 for Mata2024.Bridges.switchTransitionWeightsSum
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T18:45:20.497611+00:00
-- url     : https://prove2.me/submissions/2949ae71-98e5-4dd9-8c3d-ad603e9dbf54

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : IsMAP S) (i : E) :
    (∑ j ∈ Finset.univ.filter (fun j => j ≠ i),ENNReal.ofReal (S.rate i j/exitRate S i)) = 1 := by
  have he : 0 < exitRate S i := (hS.2.2.1 i).2.2.2.1
  have H (j : E) (hj : j ∈ Finset.univ.filter (fun j => j ≠ i)) :
      0 ≤ S.rate i j/exitRate S i :=
    div_nonneg (((hS.2.2.1 i).2.2.2.2 j (Finset.mem_filter.mp hj).2.symm).1) he.le
  rw [← ENNReal.ofReal_sum_of_nonneg H,← Finset.sum_div]
  change ENNReal.ofReal (exitRate S i/exitRate S i) = 1
  rw [div_self he.ne',ENNReal.ofReal_one]
