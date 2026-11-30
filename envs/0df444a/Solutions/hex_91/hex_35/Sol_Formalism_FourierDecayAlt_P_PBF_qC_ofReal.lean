-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBF.qC_ofReal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T07:44:21.461372+00:00
-- url     : https://prove2.me/submissions/8cf7ab19-957e-4622-93dc-e6565b5a1904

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
theorem _root_.solution (y : ℝ) :
    M.qC P (y : ℂ) = ((-(P.T * P.T') * ∏ i ∈ Icc 1 P.k, ((y + 1 / 2 + P.u i) * (y + 1 / 2 + P.u' i)) : ℝ) : ℂ) := by
  unfold M.qC
  push_cast
  ring
end Formalism.FourierDecayAlt.P.PBF
