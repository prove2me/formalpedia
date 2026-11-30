-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.new_variable_weighted_homogeneous
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:39:31.431195+00:00
-- url     : https://prove2.me/submissions/9ce26722-199f-440a-94ac-80bcc9926076

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning
variable {n' k : ℕ}
variable {O : Type} [CommRing O] [IsDomain O]
variable {p : ℕ} [Fact p.Prime] [NeZero n'] [Algebra (WF p n') O]
namespace Formalism.MainNotions.G.WittFrameLocaliserOrders
theorem _root_.solution (w : O) (r : ℕ) (s : Fin n') (b c : Fin k) :
    IsWeightedHomogeneous (coordinatePositionWeight n' k) (newVar w r (s, b)) (coordinatePositionWeight n' k (s, c)) := by
  have hX : IsWeightedHomogeneous (coordinatePositionWeight n' k) (X (s, b) : MvPolynomial (TV n' k) (KK O)) (coordinatePositionWeight n' k (s, c)) :=
    isWeightedHomogeneous_X (R := KK O) (coordinatePositionWeight n' k) (s, b)
  unfold newVar
  split_ifs
  · exact hX.C_mul _
  · exact hX
end Formalism.MainNotions.G.WittFrameLocaliserOrders
