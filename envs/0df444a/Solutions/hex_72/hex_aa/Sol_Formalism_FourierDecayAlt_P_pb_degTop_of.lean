-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.pb_degTop_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T01:49:31.027103+00:00
-- url     : https://prove2.me/submissions/a33cf3f7-2099-4de4-8c81-bcf2702eecde

import Definitions.hex_14.hex_ae.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GaugeNormPower
import Definitions.hex_4c.hex_f9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MatrixUnitZeroZeroEqInsert
import Definitions.hex_ba.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBTAsm
import Definitions.hex_75.hex_f8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PbTopFirstOf
import Theorems.hex_e6.hex_1d.Thm_Formalism_FourierDecayAlt_P_degree_top_of_parts
import Theorems.hex_d9.hex_b3.Thm_Formalism_FourierDecayAlt_P_density_constant
import Theorems.hex_cf.hex_0e.Thm_Formalism_FourierDecayAlt_P_word_recursion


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
theorem _root_.solution (hRA : PBN.RadAATop) (hPT : PBN.PolyTop) : Formalism.FourierDecayAlt.KB.DegTop :=
  degree_top_of_parts word_recursion hRA hPT density_constant
end Formalism.FourierDecayAlt.P
