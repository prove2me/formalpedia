-- Prove2me | solution 1 for P2M_PositivityTheory_LocInh__CD_aB_4824311965f2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:01:29.552561+00:00
-- url     : https://prove2.me/submissions/061ce686-c3c1-4278-af0e-5f698f5ab801

import Mathlib
import Definitions.hex_77.hex_ce.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_FrobAinfMapFrobenius
import Definitions.hex_ad.hex_fe.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_AinfMapSurjective
import Theorems.hex_29.hex_5f.Thm_GroundTheory_PAdicHodge_ACris_iota_algebraMap
import Theorems.hex_dd.hex_8f.Thm_PositivityTheory_LocInh_frob_aB_apply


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
variable {l : ℕ} [Fact l.Prime]
namespace PositivityTheory.LocInh
theorem _root_.solution (a : Ainf l) :
    ιCD l (Per6.aB l a) = algebraMap (Per6.BdRp l) (Per6.BdR l) (Per6.aD l a) := by
  rw [frob_aB_apply, ιCD_cB, cD_apply, ACris.iota_algebraMap]
  rfl
end PositivityTheory.LocInh
