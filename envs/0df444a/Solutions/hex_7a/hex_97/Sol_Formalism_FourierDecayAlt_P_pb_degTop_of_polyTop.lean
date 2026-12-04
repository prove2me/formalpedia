-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.pb_degTop_of_polyTop
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T13:19:58.567621+00:00
-- url     : https://prove2.me/submissions/5046f511-c234-446a-a502-27bdbdca97a8

import Definitions.hex_b8.hex_90.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MinorCellOfPartsAlt
import Definitions.hex_e0.hex_c2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WeylCellMulVecBasis
import Definitions.hex_dd.hex_c8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HasDerivAtNormPow
import Definitions.hex_b0.hex_40.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RaisingCompactSupport
import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_JacquetRaisingOperator
import Definitions.hex_55.hex_e7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadialSideRaising
import Definitions.hex_75.hex_f8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PbTopFirstOf
import Definitions.hex_3b.hex_5c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PbDegTopOfPolyTop
import Theorems.hex_39.hex_02.Thm_Formalism_FourierDecayAlt_P_radial_raising_top
import Theorems.hex_72.hex_aa.Thm_Formalism_FourierDecayAlt_P_pb_degTop_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution (hPT : PBN.PolyTop) : Formalism.FourierDecayAlt.KB.DegTop := pb_degTop_of radial_raising_top hPT
end Formalism.FourierDecayAlt.P
