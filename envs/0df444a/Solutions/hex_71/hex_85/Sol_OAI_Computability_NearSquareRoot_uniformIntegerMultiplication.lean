-- Prove2me | solution 1 for OAI.Computability.NearSquareRoot.uniformIntegerMultiplication
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @loader3229
-- created : 2026-12-03T15:30:25.08243+00:00
-- url     : https://prove2.me/submissions/691341d5-02ac-4d06-a3b5-53d007e9cb3c
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_b1.hex_59.Def_OAIIntMulTapes
import Definitions.hex_08.hex_ea.Def_OAI_HighLevelBridge
import Theorems.hex_6a.hex_da.Thm_OAI_Computability_NearSquareRoot_uniformMultiplication

open OAI.Computability.NearSquareRoot

theorem solution : UniformWorstCaseSpec := by
  exact uniformMultiplicationSpec_iff_worstCase.mp uniformMultiplication
