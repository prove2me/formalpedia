-- Prove2me | solution 1 for ModPHammingCapacity.exact_p3_n32_n33_n49_separation
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T22:38:24.867146+00:00
-- url     : https://prove2.me/submissions/0aa658b2-d5ac-4afb-a4d0-c7453a59e21f

import Definitions.hex_ed.hex_16.Def_ModPHammingCapacity_9KYBYH

open ModPHammingCapacity

theorem solution :
    (barLambdaMinP3 32 < 0 ∧
      barDegP3 32 + (-barLambdaMinP3 32) > (rankP3 32 : Int) * (-barLambdaMinP3 32)) ∧
    (barLambdaMinP3 33 < 0 ∧
      barDegP3 33 + (-barLambdaMinP3 33) > (rankP3 33 : Int) * (-barLambdaMinP3 33)) ∧
    (barLambdaMinP3 49 < 0 ∧
      barDegP3 49 + (-barLambdaMinP3 49) > (rankP3 49 : Int) * (-barLambdaMinP3 49)) := by
  decide +kernel
