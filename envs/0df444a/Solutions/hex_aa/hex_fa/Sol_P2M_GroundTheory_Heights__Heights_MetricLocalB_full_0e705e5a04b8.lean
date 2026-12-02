-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_MetricLocalB_full_0e705e5a04b8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T18:09:56.961285+00:00
-- url     : https://prove2.me/submissions/af82139c-3cbc-46e3-809b-027f77924483

import Mathlib
import Definitions.hex_6d.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_RationalSections_ThmISt
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_ff.hex_f3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterExtLocal
import Definitions.hex_ad.hex_b1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedG
import Definitions.hex_36.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_MetricLocalB
import Theorems.hex_9d.hex_b5.Thm_P2M_GroundTheory_Heights__Heights_MetricLocalB_induct_ecf42be7fe2b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2
namespace GroundTheory.Heights₂.Heights
namespace MetricLocalB
theorem _root_.solution : MetricLocalStatement := by
  intro K _ ι _ I hI P n L L' hP hL hL' ha hh
  exact MetricLocalB.induct I hI n P L L' hP hL hL' ha hh
end MetricLocalB
end GroundTheory.Heights₂.Heights
