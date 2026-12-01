-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.expSurvivalBridgeV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T04:14:34.99787+00:00
-- url     : https://prove2.me/submissions/1217dd71-6a8d-47c5-93f7-577dcc00905e

import Mathlib
import Theorems.hex_5b.hex_1e.Thm_Kyprianou_Ch06_Bridges_expSurvivalAtZeroV2
import Theorems.hex_d8.hex_28.Thm_Kyprianou_Ch06_Bridges_expSurvivalMulV2
import Theorems.hex_be.hex_c5.Thm_Kyprianou_Ch06_Bridges_expSurvivalZeroRateV2
import Theorems.hex_47.hex_c7.Thm_Kyprianou_Ch06_Bridges_expSurvivalPosV2
import Theorems.hex_7e.hex_e0.Thm_Kyprianou_Ch06_Bridges_expSurvivalLeOneV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    (q s t : Real) (hq : 0 ≤ q) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ENNReal.ofReal (Real.exp (-q * (0 : Real))) = 1 ∧
    ENNReal.ofReal (Real.exp (-q * (s + t))) = ENNReal.ofReal (Real.exp (-q * s)) * ENNReal.ofReal (Real.exp (-q * t)) ∧
    ENNReal.ofReal (Real.exp (-(0 : Real) * t)) = 1 ∧
    0 < ENNReal.ofReal (Real.exp (-q * t)) ∧
    ENNReal.ofReal (Real.exp (-q * t)) ≤ 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact Kyprianou.Ch06.Bridges.expSurvivalAtZeroV2 q
  · exact Kyprianou.Ch06.Bridges.expSurvivalMulV2 q s t
  · exact Kyprianou.Ch06.Bridges.expSurvivalZeroRateV2 t
  · exact Kyprianou.Ch06.Bridges.expSurvivalPosV2 q t
  · exact Kyprianou.Ch06.Bridges.expSurvivalLeOneV2 q t hq ht
