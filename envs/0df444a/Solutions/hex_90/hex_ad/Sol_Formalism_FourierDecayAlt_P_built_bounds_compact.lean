-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.built_bounds_compact
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T07:00:40.214867+00:00
-- url     : https://prove2.me/submissions/71c17b56-2362-40d9-bbff-2774bc90a7ee

import Definitions.hex_78.hex_96.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PbBuiltBounds2CptOfMkTop
import Definitions.hex_da.hex_c2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEXMkTop
import Definitions.hex_3a.hex_bf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BuiltBoundsCompact
import Theorems.hex_4c.hex_d6.Thm_Formalism_FourierDecayAlt_P_pb_builtBounds2Cpt_of_mkTop
import Theorems.hex_be.hex_a2.Thm_Formalism_FourierDecayAlt_P_top_truncation_of_averages
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
theorem solution : Formalism.FourierDecayAlt.KB.BuiltBounds2Cpt := by
  exact pb_builtBounds2Cpt_of_mkTop top_truncation_of_averages
