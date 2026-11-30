-- Prove2me | solution 1 for O3.euclideanEstimateState_succ_cumulative
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:36:49.470803+00:00
-- url     : https://prove2.me/submissions/e34af9a1-c437-415c-b73d-4d5dd1a131e8

import Definitions.hex_6a.hex_70.Def_O3_Stage8EuclideanWeights
import Definitions.hex_85.hex_a1.Def_O3_Stage8EuclideanMinimizer
import Definitions.hex_7c.hex_73.Def_O3_Stage3Anchor
import Definitions.hex_8f.hex_cd.Def_O3_Stage2RouteC
import Definitions.hex_49.hex_c2.Def_O3_Stage2RouteD
import Definitions.hex_99.hex_80.Def_O3_Stage8EuclideanPhase

set_option autoImplicit true
open O3
namespace O3
theorem _root_.solution {d : ℕ}
    (P : AdmissibleInstance d 2) (M : ℝ) (k : ℕ) :
    (euclideanEstimateState P M (k + 1)).cumulativeGradient =
      (euclideanEstimateState P M k).cumulativeGradient +
        euclideanWeight (euclideanA k) •
          (euclideanEstimateObservation P M k).gradient := by
  rfl
end O3
