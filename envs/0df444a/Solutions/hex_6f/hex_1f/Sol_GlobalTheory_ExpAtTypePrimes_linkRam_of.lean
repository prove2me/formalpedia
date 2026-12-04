-- Prove2me | solution 1 for GlobalTheory.ExpAtTypePrimes.linkRam_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T04:05:13.428924+00:00
-- url     : https://prove2.me/submissions/b3bdf443-9da0-4e40-b6d8-11ad97e0c498

import Mathlib
import Definitions.hex_7a.hex_4a.Def_Formalism_LocalRingCardinality_DataErr
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_39.hex_7e.Def_Formalism_SharpRestriction_Divisibility_LiftErrorLocal
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_3f.hex_9b.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_PeriodLowerBounds
import Definitions.hex_10.hex_4a.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_ColumnAvoidanceConditions
import Definitions.hex_4d.hex_17.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PeriodBoundIff
import Theorems.hex_25.hex_af.Thm_GlobalTheory_ExpAtTypePrimes_perGe_mono
import Theorems.hex_cd.hex_a2.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PeriodLowerBounds_T_ne_g


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ExpAtTypePrimes
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G NumberField IsDedekindDomain GlobalTheory.IndefiniteRowSideFullHecke.PeriodLowerBounds
namespace GlobalTheory.ExpAtTypePrimes
theorem _root_.solution {D : D7} {L : SizeData₂ D} {X : ErrX D} {C1 : ℝ} (hE : ExpLe L X C1) (hP : PeriodBound L X C1) :
    LinkRam L := fun i w hw u μ hμ φ hφ F hF =>
  perGe_mono (mul_le_mul_of_nonneg_left (hE i w hw u) (Nat.cast_nonneg _))
    (hP i w hw u (hw ▸ T_ne_g X u i) μ hμ φ hφ F hF)
end GlobalTheory.ExpAtTypePrimes
