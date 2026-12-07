-- Prove2me | solution 1 for PositivityTheory.LocInh.tie_q
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:43:40.114992+00:00
-- url     : https://prove2.me/submissions/cfe5fbc5-679d-4559-ad64-b48a436b69f8

import Mathlib
import Definitions.hex_8c.hex_b8.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_LocTied6
import Definitions.hex_ad.hex_fe.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_AinfMapSurjective
import Definitions.hex_f8.hex_16.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_PhiGalCris
import Definitions.hex_09.hex_f1.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_InstCommRingBcris
import Definitions.hex_74.hex_ee.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_MaximalIdealEqSpanT
import Theorems.hex_c8.hex_eb.Thm_PositivityTheory_LocInh_tie_u
import Theorems.hex_df.hex_db.Thm_PositivityTheory_LocInh_uB_algebraMap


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
theorem _root_.solution (q : ℚ_[l]) : T.eB (algebraMap ℚ_[l] P.R.B q) = qB l q := by
  rw [IsScalarTower.algebraMap_apply ℚ_[l] ↥(MaximalUnramifiedExtension l) P.R.B, tie_u, uB_algebraMap]
end PositivityTheory.LocInh
