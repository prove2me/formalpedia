-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBF.Ww_cons
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T11:40:12.994405+00:00
-- url     : https://prove2.me/submissions/8c21de7d-2b04-4dc5-a895-a1c5cfba5211

import Definitions.hex_5c.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PrStarFst
import Definitions.hex_da.hex_6c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelsOfBuiltSetting
import Definitions.hex_f4.hex_a7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InsertUnitMatrixZeroApply
import Theorems.hex_60.hex_4f.Thm_Formalism_FourierDecayAlt_P_PBF_positioned_cons
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map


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
theorem _root_.solution (y : ℝ) (ys : List ℝ) (w : List C.Letter) : Ww (y :: ys) w = (Ww ys w).map upL := by
  show (D.positionted ((true, y) :: KB.plusW ys w)).drop (ys.length + 1) = _
  rw [positioned_cons, List.drop_succ_cons, Ww, List.map_drop]
end Formalism.FourierDecayAlt.P.PBF
