-- Prove2me | solution 4 for Formalism.FourierDecayAlt.P.PBF.Ww_nil
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:59:57.237468+00:00
-- url     : https://prove2.me/submissions/ce349f4d-1820-4e4c-bdfb-782a1ea46cce

import Definitions.hex_5c.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PrStarFst
import Definitions.hex_da.hex_6c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelsOfBuiltSetting
import Definitions.hex_f4.hex_a7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InsertUnitMatrixZeroApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBF
open Finset Formalism.FourierDecayAlt.Wd
theorem solution (w : List C.Letter) : Ww [] w = D.positionted w := by 
  first | rfl | exact bot_le | exact le_top | exact le_rfl | simp
