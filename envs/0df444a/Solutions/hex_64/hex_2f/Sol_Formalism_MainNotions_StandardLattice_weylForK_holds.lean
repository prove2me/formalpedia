-- Prove2me | solution 1 for Formalism.MainNotions.StandardLattice.weylForK_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:08:09.28551+00:00
-- url     : https://prove2.me/submissions/30da4583-94e8-4bbb-8589-a8a807b8152e

import Definitions.hex_0a.hex_8d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_IntegralityOfCommutation
import Definitions.hex_63.hex_57.Def_Formalism_PeriodIntegrals_ExplicitFormulaCounts_WeylForK
import Definitions.hex_62.hex_53.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_TheoremThreeHypothesesOfMultiplicity
import Theorems.hex_88.hex_1f.Thm_weylForK_closed


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.StandardLattice
namespace Formalism.MainNotions.StandardLattice
theorem _root_.solution : Formalism.MainNotions.DiscreteSeriesWeylDimension.WeylForK := weylForK_closed
end Formalism.MainNotions.StandardLattice
