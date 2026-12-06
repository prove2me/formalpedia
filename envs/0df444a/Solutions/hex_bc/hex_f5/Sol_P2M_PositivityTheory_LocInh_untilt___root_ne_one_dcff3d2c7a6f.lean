-- Prove2me | solution 1 for P2M_PositivityTheory_LocInh_untilt___root_ne_one_dcff3d2c7a6f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:16:33.731695+00:00
-- url     : https://prove2.me/submissions/bed32d8b-6023-4fc6-99c6-0fc98c7b44f5

import Mathlib
import Definitions.hex_8c.hex_b8.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_LocTied6
import Definitions.hex_ad.hex_fe.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_AinfMapSurjective
import Definitions.hex_f8.hex_16.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_PhiGalCris
import Definitions.hex_09.hex_f1.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_InstCommRingBcris
import Definitions.hex_74.hex_ee.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_MaximalIdealEqSpanT
import Theorems.hex_83.hex_ed.Thm_P2M_PositivityTheory_LocInh_untilt___root_3b56e084dc36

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
namespace PositivityTheory.LocInh
theorem _root_.solution (AI : LocAinf l P) :
    PreTilt.untilt ((frobeniusEquiv (PreTilt ↥(normInteger ℂ_[l]) l) l).symm
      (Per6.tiltMap l AI.ε)) ≠ 1 := by
  rw [untilt_ε_root]
  exact fun h => AI.ζ_one ((Per6.intEquiv l).injective (h.trans (map_one _).symm))
end PositivityTheory.LocInh
