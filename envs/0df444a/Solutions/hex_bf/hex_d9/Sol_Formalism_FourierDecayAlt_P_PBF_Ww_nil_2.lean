-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.PBF.Ww_nil
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T06:49:45.136302+00:00
-- url     : https://prove2.me/submissions/782ab462-a96a-44a3-b36c-6c50eb5fc983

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
namespace Formalism.FourierDecayAlt.P.PBF
theorem _root_.solution (w : List C.Letter) : Ww [] w = D.positionted w := rfl
end Formalism.FourierDecayAlt.P.PBF
