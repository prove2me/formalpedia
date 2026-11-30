-- Prove2me | solution 1 for ReciprocityTheory.MultiplicativeHeights.Closed.normLength
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-25T15:58:43.013923+00:00
-- url     : https://prove2.me/submissions/9618707a-47c0-4a9a-9242-ee9565ecca4e

import Definitions.hex_78.hex_be.Def_ReciprocityTheory_SemistableReduction_FinrankRestrictTotalDegree
import Definitions.hex_7a.hex_8f.Def_ReciprocityTheory_SemistableReduction_RankEqualityHolds
import Definitions.hex_90.hex_7d.Def_ReciprocityTheory_SemistableReduction_CauchyInequalityOnTorus
import Definitions.hex_d1.hex_88.Def_ReciprocityTheory_SemistableReduction_GenericImageFinite
import Definitions.hex_03.hex_bc.Def_ReciprocityTheory_SemistableReduction_IntegralClosureRankAndResidueTrdegLe
import Definitions.hex_7b.hex_44.Def_ReciprocityTheory_SemistableReduction_GaussExtensionAndResidueTrdegEq
import Mathlib
import Definitions.hex_67.hex_c0.Def_ReciprocityTheory_SemistableReduction_DetSubtypeCompAssociatedProd
import Definitions.hex_2e.hex_8a.Def_ReciprocityTheory_SemistableReduction_NormValuationEqFactorization
import Definitions.hex_10.hex_09.Def_ReciprocityTheory_SemistableReduction_AlgAll
import Theorems.hex_2c.hex_5d.Thm_ReciprocityTheory_MultiplicativeHeights_gaugeSplitting_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.MultiplicativeHeights ReciprocityTheory.MultiplicativeHeights.Closed
open ReciprocityTheory.MultiplicativeHeights
namespace ReciprocityTheory.MultiplicativeHeights.Closed
theorem _root_.solution : NormLengthStatement := gaugeSplitting_holds
end ReciprocityTheory.MultiplicativeHeights.Closed
