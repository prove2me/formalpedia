-- Prove2me | solution 1 for Formalism.MainNotions.Inhab.lamDef_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T13:14:05.529436+00:00
-- url     : https://prove2.me/submissions/95d80ac9-c768-4677-99b6-682c732363e9

import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_1e.hex_40.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraZero
import Definitions.hex_c7.hex_ee.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraKer
import Definitions.hex_f5.hex_71.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraNch
import Definitions.hex_67.hex_87.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraNew

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions NumberField IsDedekindDomain
open scoped TensorProduct
namespace Formalism.MainNotions.Inhab
theorem _root_.solution (D : D7) [∀ j, Subsingleton (D.what₂.Mj j)] : DV.LamDef D :=
  fun _ _ _ _ _ h => absurd (Subsingleton.elim _ _) h
end Formalism.MainNotions.Inhab
