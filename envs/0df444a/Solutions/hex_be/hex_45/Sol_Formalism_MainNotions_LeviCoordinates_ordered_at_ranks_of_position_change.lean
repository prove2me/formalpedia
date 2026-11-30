-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.ordered_at_ranks_of_position_change
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:33:38.852968+00:00
-- url     : https://prove2.me/submissions/f369a260-1899-4c08-bad0-0718fef8f62c

import Definitions.hex_de.hex_94.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_ExistsTowerOfLocalSetting
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_51.hex_06.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_OrderedAtRanksOfPositionChange
import Theorems.hex_e2.hex_76.Thm_Formalism_MainNotions_LeviCoordinates_local_transport_of_position_change
import Theorems.hex_d1.hex_a3.Thm_Formalism_MainNotions_LeviCoordinates_ordered_at_ranks_of_tower_hyp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ContDiff
open Formalism.MainNotions.S Formalism.MainNotions.CayleySignature Formalism.BasicNotions
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.MainNotions.LeviCoordinates
theorem _root_.solution (D : D7) (X : ThetaX D) (C : ℝ) (h3 : PointsLemma D X) (h4 : Step4 D X) (hD : DiscreteSeriesUniqueUpToUnitaryEquiv)
    (hC : HighestWeightUnique) (hP : PositionChange) : OrderedAtRanks D C :=
  ordered_at_ranks_of_tower_hyp D X C h3 h4 (local_transport_of_position_change hD hC hP)
end Formalism.MainNotions.LeviCoordinates
