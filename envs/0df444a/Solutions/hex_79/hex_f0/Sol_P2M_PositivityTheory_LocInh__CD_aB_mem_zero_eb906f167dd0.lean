-- Prove2me | solution 1 for P2M_PositivityTheory_LocInh__CD_aB_mem_zero_eb906f167dd0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T04:10:19.989945+00:00
-- url     : https://prove2.me/submissions/4c10d8cd-7fa3-42e0-ad3d-d42367189ea4

import Mathlib
import Definitions.hex_77.hex_ce.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_FrobAinfMapFrobenius
import Definitions.hex_ad.hex_fe.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_AinfMapSurjective
import Theorems.hex_9f.hex_2d.Thm_P2M_PositivityTheory_LocInh__CD_aB_4824311965f2
import Theorems.hex_6b.hex_f8.Thm_GroundTheory_PAdicHodge_IsPerfectoidField_mem_fil_zero_iff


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
theorem _root_.solution (a : Ainf l) : ιCD l (Per6.aB l a) ∈ Per6.FilD l 0 := by
  rw [ιCD_aB]
  exact (IsPerfectoidField.mem_fil_zero_iff ℂ_[l] l).2 ⟨_, rfl⟩
end PositivityTheory.LocInh
