-- Prove2me | solution 1 for P2M_period_ring_base_BaseC___eq_e4b28e3ff458
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:37:20.082175+00:00
-- url     : https://prove2.me/submissions/81554c70-1f7b-4d8b-9cc9-33aaeb5dda12

import Definitions.hex_ef.hex_45.Def_Development_WeilBound_RepresentationTheoryGL_PeriodRingBases_PeriodRingUnits_DieudonneManinBasisModification
import Definitions.hex_ad.hex_fe.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_AinfMapSurjective
import Definitions.hex_91.hex_1b.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_InvRestrictScalarsMem
import Definitions.hex_33.hex_6a.Def_Development_WeilBound_RepresentationTheoryGL_PeriodRingBases_AinfPlusInjectivity_ABInjective
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_e5.hex_13.Thm_P2M_Formalism_Per6_Loc2_lift_mk__727f58f5637a
import Theorems.hex_b3.hex_f1.Thm_PositivityTheory_LocInh_bcris_hom_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open period_ring_base
open Formalism.Per6 hiding σB aB
open GroundTheory.PAdicHodge DeRhamPotentiallySemistable.DRPst PfDRPst Matrix
open period_ring_base.BaseC
variable {l : ℕ} [Fact l.Prime]
namespace period_ring_base.BaseC
theorem _root_.solution : ι l = PositivityTheory.LocInh.ιCD l :=
  PositivityTheory.LocInh.bcris_hom_ext fun x =>
    (Loc2.lift_mk₀ (iC l) (isUnit_iC_l l) (isUnit_image_period l) x).trans (PositivityTheory.LocInh.ιCD_cB x).symm
end period_ring_base.BaseC
