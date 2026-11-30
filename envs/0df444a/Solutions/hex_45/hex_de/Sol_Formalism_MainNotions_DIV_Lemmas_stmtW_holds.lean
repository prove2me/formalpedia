-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Lemmas.stmtW_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:05:51.46239+00:00
-- url     : https://prove2.me/submissions/d9dfab49-18e6-4bbb-b759-797e5d031fcf

import Definitions.hex_8a.hex_85.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_WeightFramesOfSubgroupFrames
import Definitions.hex_81.hex_2c.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_GenFrameSB
import Definitions.hex_12.hex_42.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_GenericFramesLetters
import Theorems.hex_fc.hex_d8.Thm_Formalism_MainNotions_DIV_Lemmas_theta_isometry_facts_hold

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Lemmas
namespace Formalism.MainNotions.DIV.Lemmas
theorem _root_.solution (D : D7) : Formalism.MainNotions.OrbitPlaces.WeightsFromStandardBasis D := fun _ => theta_isometry_facts_hold D
end Formalism.MainNotions.DIV.Lemmas
