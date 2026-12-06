-- Prove2me | solution 1 for PositivityTheory.LocInh.maximalIdeal_eq_span_t
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T04:21:36.313489+00:00
-- url     : https://prove2.me/submissions/0c7b0856-e0c3-4fe0-a802-2b918df862a0

import Mathlib
import Definitions.hex_8c.hex_b8.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_LocTied6
import Definitions.hex_ad.hex_fe.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_AinfMapSurjective
import Definitions.hex_f8.hex_16.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_PhiGalCris
import Definitions.hex_09.hex_f1.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_InstCommRingBcris
import Definitions.hex_74.hex_ee.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_MaximalIdealEqSpanT
import Theorems.hex_bc.hex_f5.Thm_P2M_PositivityTheory_LocInh_untilt___root_ne_one_dcff3d2c7a6f
import Theorems.hex_77.hex_d4.Thm_GroundTheory_PAdicHodge_maximalIdeal_eq_span_fontaineT


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.LocInh
open GroundTheory.PAdicHodge Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} {AI : LocAinf l P}
variable (T : LocTied6 l P AI)
namespace PositivityTheory.LocInh
theorem _root_.solution (AI : LocAinf l P) : IsLocalRing.maximalIdeal (Per6.BdRp l) =
    Ideal.span {fontaineT (Per6.tiltMap l AI.ε) (untilt_ε AI)} :=
  maximalIdeal_eq_span_fontaineT (untilt_ε AI) (untilt_ε_root_ne_one AI)
end PositivityTheory.LocInh
