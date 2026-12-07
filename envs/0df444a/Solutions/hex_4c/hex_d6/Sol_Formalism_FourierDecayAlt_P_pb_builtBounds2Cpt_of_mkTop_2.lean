-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.pb_builtBounds2Cpt_of_mkTop
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:51:50.003817+00:00
-- url     : https://prove2.me/submissions/e9e2b6ac-f039-4ffe-9273-d30852701d1a

import Definitions.hex_dc.hex_9f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BuiltBoundsCompactOfHeadTop
import Definitions.hex_2d.hex_ef.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PbHeadTopOfMkTop
import Definitions.hex_78.hex_96.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PbBuiltBounds2CptOfMkTop
import Theorems.hex_f5.hex_2e.Thm_Formalism_FourierDecayAlt_P_built_bounds_compact_of_head_top
import Theorems.hex_26.hex_31.Thm_Formalism_FourierDecayAlt_P_pb_headTop_of_mkTop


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
theorem _root_.solution (hM : CutEX.MkTop) : Formalism.FourierDecayAlt.KB.BuiltBounds2Cpt :=
  built_bounds_compact_of_head_top (pb_headTop_of_mkTop hM)
end Formalism.FourierDecayAlt.P
