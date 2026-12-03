-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBF.cutWord_pairwise
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T06:51:12.893359+00:00
-- url     : https://prove2.me/submissions/f72523c0-c5d7-403c-8e7f-80a4453792cf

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
variable (P : M.Par)
namespace Formalism.FourierDecayAlt.P.PBF
theorem _root_.solution {l0 : ℕ} {v : List C.Letter} (h : KB.CutWord P l0 v) :
    v.Pairwise (fun a b => 2 < |a.2 - b.2|) := by
  rw [List.pairwise_iff_get]
  intro i j hij
  exact h.2 i j (ne_of_lt hij)
end Formalism.FourierDecayAlt.P.PBF
