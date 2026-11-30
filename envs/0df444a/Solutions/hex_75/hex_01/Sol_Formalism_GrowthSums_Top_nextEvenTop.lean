-- Prove2me | solution 1 for Formalism.GrowthSums.Top.nextEvenTop
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T02:58:21.47425+00:00
-- url     : https://prove2.me/submissions/03569acb-7cb3-4888-8385-13bf5291b346

import Definitions.hex_47.hex_ba.Def_Formalism_GrowthSums_FactorialBaseGrowth_Coarse
import Definitions.hex_14.hex_ae.Def_Formalism_GrowthSums_FactorialBaseGrowth_Harmonic
import Definitions.hex_bc.hex_27.Def_Formalism_GrowthSums_FactorialBaseGrowth_QuadraticExponentIdentity
import Definitions.hex_12.hex_68.Def_Formalism_GrowthSums_FactorialBaseGrowth_Segment
import Definitions.hex_56.hex_5c.Def_Formalism_GrowthSums_FactorialBaseGrowth_NextEvenTopHolds
import Definitions.hex_7a.hex_64.Def_Formalism_GrowthSums_FactorialBaseGrowth_LogCoef
import Definitions.hex_b1.hex_35.Def_Formalism_GrowthSums_FactorialBaseGrowth_Length
import Definitions.hex_02.hex_c0.Def_Formalism_GrowthSums_FactorialBaseGrowth_KapPrime
import Mathlib
import Definitions.hex_94.hex_82.Def_Formalism_GrowthSums_FactorialBaseGrowth_PathBasisOfCount
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Theorems.hex_7b.hex_63.Thm_Formalism_GrowthSums_next_even_top_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.GrowthSums Formalism.GrowthSums.Top
namespace Formalism.GrowthSums.Top
theorem _root_.solution : Formalism.GrowthSums.NextEvenTop := Formalism.GrowthSums.next_even_top_holds
end Formalism.GrowthSums.Top
