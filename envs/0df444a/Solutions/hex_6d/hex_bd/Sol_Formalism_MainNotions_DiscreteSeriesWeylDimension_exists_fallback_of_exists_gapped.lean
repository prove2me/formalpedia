-- Prove2me | solution 1 for Formalism.MainNotions.DiscreteSeriesWeylDimension.exists_fallback_of_exists_gapped
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:27:08.915375+00:00
-- url     : https://prove2.me/submissions/c0932360-73f8-4c58-8c40-8bf82bc06373

import Definitions.hex_df.hex_7d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCPX
import Definitions.hex_c0.hex_e3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DiscreteSeriesWeylDimension
import Definitions.hex_17.hex_1b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_DegreeL2RangeHypothesis
import Definitions.hex_51.hex_06.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_OrderedAtRanksOfPositionChange
import Definitions.hex_b8.hex_1c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_TheoremBConstants
import Definitions.hex_f9.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LowestKTypeMultiplicity
import Definitions.hex_85.hex_37.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ExpansionFromLemmaB
import Definitions.hex_2a.hex_a1.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeGapDS
import Definitions.hex_2a.hex_53.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyFormalDegreeLowerBound
import Definitions.hex_1c.hex_46.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLitG
import Theorems.hex_0a.hex_c7.Thm_Formalism_MainNotions_GapDS_thrE_le_thrX

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology Finset
open scoped InnerProductSpace ContDiff Convolution
open Formalism Formalism.MainNotions Formalism.MainNotions.DiscreteSeriesWeylDimension
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S
namespace Formalism.MainNotions.DiscreteSeriesWeylDimension
theorem _root_.solution (h : DiscreteSeriesExistsG) : DiscreteSeriesExistsFallback := by
  intro n ε lam hl g hg hlt
  exact h n ε lam hl g hg (lt_of_le_of_lt (Formalism.MainNotions.GapDS.thrE_le_thrX ε) hlt)
end Formalism.MainNotions.DiscreteSeriesWeylDimension
