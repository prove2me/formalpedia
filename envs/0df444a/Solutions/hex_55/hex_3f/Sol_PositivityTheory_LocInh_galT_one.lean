-- Prove2me | solution 1 for PositivityTheory.LocInh.galT_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:14:39.616005+00:00
-- url     : https://prove2.me/submissions/c0add30a-38c7-4b53-b4c1-029e37975788

import Mathlib
import Definitions.hex_77.hex_ce.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_FrobAinfMapFrobenius
import Definitions.hex_ad.hex_fe.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_AinfMapSurjective
import Theorems.hex_c3.hex_d9.Thm_PositivityTheory_LocInh_galT_ext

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
theorem _root_.solution (x : OCb l) : galT (1 : GQ l) x = x :=
  galT_ext fun _ y hy => ⟨y, by rw [map_one]; rfl, hy⟩
end PositivityTheory.LocInh
