-- Prove2me | solution 1 for Formalism.MainNotions.BridgeHW.lWeylAll_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:56:08.901233+00:00
-- url     : https://prove2.me/submissions/4e656fb9-966d-4eed-8048-8ebe453fc8ca

import Definitions.hex_c0.hex_e3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DiscreteSeriesWeylDimension
import Definitions.hex_64.hex_2f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeHW
import Theorems.hex_83.hex_b0.Thm_Formalism_MainNotions_BridgeHW_highest_weight_exists_bis
import Theorems.hex_06.hex_05.Thm_Formalism_MainNotions_DiscreteSeriesWeylDimension_weyl_dimension_of_highest_weight


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeHW
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S
variable {eps : ℝ} (Fm : FamP eps)
variable [Fact Formalism.MainNotions.DiscreteSeriesWeylDimension.HighestWeightExists]
namespace Formalism.MainNotions.BridgeHW
theorem _root_.solution (weylLawBound : LocalBesselAndTopKernel.FirstSizeStatement) (gc : AdmissibleBoundsFromSource.GivC) : AdmissibleBoundsFromSource.FamilyWeylDimension Fm gc :=
  DiscreteSeriesWeylDimension.weyl_dimension_of_highest_weight Fm weylLawBound highest_weight_exists_bis gc
end Formalism.MainNotions.BridgeHW
