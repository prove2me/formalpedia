-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ChowHeightRecQ_of_local_24db942fd4aa
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T15:38:08.719468+00:00
-- url     : https://prove2.me/submissions/090740e8-b9df-4f0e-9c7d-2fa89b2fef20

import Mathlib
import Definitions.hex_0c.hex_49.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PRecQOfRecursion
import Definitions.hex_90.hex_35.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PRecursion
import Definitions.hex_f1.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_ContinuousHermNormGroup
import Definitions.hex_fa.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PBaseChangeAvoid
import Definitions.hex_3e.hex_22.Def_GroundTheory_HeightsAndTheta_Heights_VerticalDivisors_Imports
import Definitions.hex_44.hex_95.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PChowHeightRecQ
import Theorems.hex_08.hex_3e.Thm_P2M_GroundTheory_Heights__Heights_ChowHeightRecQ_chowHtAt_zero_groups_449f738490f9
import Theorems.hex_85.hex_42.Thm_P2M_GroundTheory_Heights__Heights_ChowHeightRecQ_stepAt_2f672b1f83fc
import Theorems.hex_f3.hex_33.Thm_P2M_GroundTheory_Heights__Heights_ChowHeightRecQ_horizontalAt_a8c8b34a8199
import Theorems.hex_0a.hex_cd.Thm_P2M_GroundTheory_Heights__Heights_RecQOfRecursion_ne_zero_of_isChowFormCycle_98bd857a68c7


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
noncomputable section
open GroundTheory.Heights₂.Heights.ChowHeightRecQ
open MvPolynomial NumberField
open ReciprocityTheory.ChartRestriction.G.Geo (MRing PBlk IsArithVar IsHorizontal divSupp multAt geoNum charOf arInt)
variable {n : ℕ}
namespace GroundTheory.Heights₂.Heights.ChowHeightRecQ
theorem _root_.solution (hSV : ChowFormSectionVertical.Statement) (hA : MahlerSection.Statement)
    (hB : ChowFormBaseChange.Statement) (hAv : BaseChangeAvoid.Statement) (hSec : ChowFormSection.Statement)
    (hV : ObjectsChow.VertPartEq.Statement) (hC : ComplexFibreCycle.Statement)
    (hI : ConeIntegralPts.Statement) : ChowHeightRecQ.Statement := by
  intro n S hS
  refine ⟨fun δ P f u hP hf hu => ?_, fun e δ P f u g d hP hf hu hg => ?_⟩
  · obtain ⟨h, hcyc⟩ := stepAt hSV hA hB hAv hSec hV hC hI S hS hP hf hu
    rw [h, chowHtAt_zero_groups _ _ (RecQOfRecursion.ne_zero_of_isChowFormCycle hcyc), zero_add]
  · obtain ⟨h, hcyc⟩ := stepAt hSV hA hB hAv hSec hV hC hI S hS hP hf hu
    rw [h, horizontalAt S hS hP hf hu hg hcyc, IndefiniteRowSideFullHecke.ArithBezout.vertPart, ← add_sub_assoc,
      ← finsum_mem_add_distrib (ReciprocityTheory.ChartRestriction.G.Geo.divSupp_finite _ _)]
    congr 1
    refine finsum_mem_congr rfl fun W _ => ?_
    split_ifs <;> ring
end GroundTheory.Heights₂.Heights.ChowHeightRecQ
