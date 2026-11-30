-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBF.Lw_append_Ww
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T08:12:43.700883+00:00
-- url     : https://prove2.me/submissions/f0a100ba-6533-4554-b97f-b6507e357904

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
theorem _root_.solution (ys : List ℝ) (w : List C.Letter) : Lw ys w ++ Ww ys w = D.positionted (KB.plusW ys w) :=
  List.take_append_drop _ _
end Formalism.FourierDecayAlt.P.PBF
