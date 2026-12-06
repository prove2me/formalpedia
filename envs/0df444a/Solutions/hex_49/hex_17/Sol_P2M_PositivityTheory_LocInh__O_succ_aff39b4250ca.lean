-- Prove2me | solution 1 for P2M_PositivityTheory_LocInh__O_succ_aff39b4250ca
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:00:34.529487+00:00
-- url     : https://prove2.me/submissions/44ba471c-cc3b-4c3c-a770-db407f4a7976

import Mathlib
import Definitions.hex_77.hex_ce.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_FrobAinfMapFrobenius
import Definitions.hex_ad.hex_fe.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_AinfMapSurjective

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
theorem _root_.solution (n : ℕ) : ζO l (n + 1) ^ l = ζO l n := by
  rw [ζO, ζO, ← map_pow, rootSeqInt_succ_pow]
end PositivityTheory.LocInh
