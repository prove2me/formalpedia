-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.expSurvivalNNBridgeV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T04:32:20.756285+00:00
-- url     : https://prove2.me/submissions/84998f92-7646-4c11-996a-d7c8303ee438

import Mathlib
import Theorems.hex_7b.hex_8f.Thm_Kyprianou_Ch06_Bridges_expSurvivalNNZeroV2
import Theorems.hex_ec.hex_29.Thm_Kyprianou_Ch06_Bridges_expSurvivalNNAddV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    (q : Real) (s t : NNReal) : ENNReal.ofReal (Real.exp (-q * ((0 : NNReal) : Real))) = 1 ∧
    ENNReal.ofReal (Real.exp (-q * ((s + t : NNReal) : Real))) =
    ENNReal.ofReal (Real.exp (-q * (s : Real))) * ENNReal.ofReal (Real.exp (-q * (t : Real))) := by
  exact ⟨Kyprianou.Ch06.Bridges.expSurvivalNNZeroV2 q,
    Kyprianou.Ch06.Bridges.expSurvivalNNAddV2 q s t⟩
