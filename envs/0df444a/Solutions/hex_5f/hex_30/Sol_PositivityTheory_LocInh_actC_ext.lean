-- Prove2me | solution 1 for PositivityTheory.LocInh.actC_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T03:59:50.168657+00:00
-- url     : https://prove2.me/submissions/7ca0dfc4-fcfb-4435-8d72-6cfd96cca3d9

import Mathlib
import Definitions.hex_77.hex_ce.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_FrobAinfMapFrobenius
import Definitions.hex_ad.hex_fe.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_AinfMapSurjective
import Theorems.hex_e3.hex_9c.Thm_GroundTheory_PAdicHodge_galCp_coe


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
theorem _root_.solution (g : GQ l) (x : Om l) : actC l g (x : ℂ_[l]) = ((g x : Om l) : ℂ_[l]) :=
  galCp_coe (Per6.toBot g) x
end PositivityTheory.LocInh
