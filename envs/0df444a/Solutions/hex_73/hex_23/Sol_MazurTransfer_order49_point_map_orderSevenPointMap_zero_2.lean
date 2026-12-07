-- Prove2me | solution 2 for MazurTransfer.order49_point_map_orderSevenPointMap_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:53:06.450749+00:00
-- url     : https://prove2.me/submissions/899f2c80-c8b5-49a0-b073-bdd255302c40

import Mathlib
import Definitions.hex_a0.hex_f3.Def_MazurTransfer_Order49DirectArithmeticData
import Definitions.hex_ee.hex_35.Def_MazurTransfer_Order49SelectionEvaluationData
import Definitions.hex_46.hex_4c.Def_MazurTransfer_Order49SevenIsogenyPointConstructors
open Polynomial
theorem solution (d : ℚ) [(MazurTorsion.Kubert.orderSevenFamily d).IsElliptic] :
    MazurTorsion.Kubert.orderSevenPointMap d 0 = 0 := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _ | simp
