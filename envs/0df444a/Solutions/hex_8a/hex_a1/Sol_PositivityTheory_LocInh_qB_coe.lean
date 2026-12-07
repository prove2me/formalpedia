-- Prove2me | solution 1 for PositivityTheory.LocInh.qB_coe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:21:27.599499+00:00
-- url     : https://prove2.me/submissions/a50ffbd4-453b-485a-b7a9-371b87dfd56b

import Mathlib
import Definitions.hex_77.hex_ce.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_FrobAinfMapFrobenius
import Definitions.hex_ad.hex_fe.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_AinfMapSurjective
import Theorems.hex_da.hex_de.Thm_PositivityTheory_LocInh_ainf_zA
import Theorems.hex_dd.hex_8f.Thm_PositivityTheory_LocInh_frob_aB_apply
import Theorems.hex_a7.hex_ed.Thm_PositivityTheory_LocInh_frob_qB_coe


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
theorem _root_.solution (z : ℤ_[l]) : qB l (z : ℚ_[l]) = Per6.zB l z := by
  rw [frob_qB_coe, Per6.zB, RingHom.comp_apply, frob_aB_apply, ainf_zA]
end PositivityTheory.LocInh
