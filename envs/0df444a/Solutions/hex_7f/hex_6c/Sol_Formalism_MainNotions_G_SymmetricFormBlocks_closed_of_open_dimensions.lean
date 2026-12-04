-- Prove2me | solution 1 for Formalism.MainNotions.G.SymmetricFormBlocks.closed_of_open_dimensions
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T15:31:51.977614+00:00
-- url     : https://prove2.me/submissions/cde01441-0a31-4e38-aef1-b3cc9b4c7956

import Definitions.hex_0c.hex_fe.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_DirectionsOfPositivePart
import Definitions.hex_33.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_RestDimBCProved
import Definitions.hex_70.hex_72.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_PositiveOfDimensionChange
import Theorems.hex_9a.hex_09.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_positive_of_dimension_change
import Theorems.hex_01.hex_ee.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_closed_of_open_positive


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.SymmetricFormBlocks
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.CountingStatementReduction
namespace Formalism.MainNotions.G.SymmetricFormBlocks
theorem _root_.solution (D : Formalism.BasicNotions.D7) (h : RestOpen6E D) : IntegralityFromMetricForLargeConstants D :=
  closed_of_open_positive D (positive_of_dimension_change D h)
end Formalism.MainNotions.G.SymmetricFormBlocks
