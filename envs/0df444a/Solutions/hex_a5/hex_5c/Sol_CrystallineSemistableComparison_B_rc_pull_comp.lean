-- Prove2me | solution 1 for CrystallineSemistableComparison.B.rc_pull_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T09:01:29.114154+00:00
-- url     : https://prove2.me/submissions/a971c6a2-d0e4-43a8-9835-15ece02a7156

import Mathlib
import Definitions.hex_8d.hex_1e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_XSmulSucc
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_93.hex_0a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_FRiCalc
import Theorems.hex_85.hex_3b.Thm_CrystallineSemistableComparison_P_pull_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Polynomial CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.B
universe w w' v u v' u' v'' u''
open CrystallineSemistableComparison CrystallineSemistableComparison.B
namespace CrystallineSemistableComparison.B
theorem _root_.solution {R : Type} [CommRing R] {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']
    {C'' : Type u''} [Category.{v''} C''] {F : C ⥤ ModuleCat.{w} R} {F' : C' ⥤ ModuleCat.{w} R}
    {F'' : C'' ⥤ ModuleCat.{w} R} (m : Mor F F' (RingHom.id R)) (m' : Mor F' F'' (RingHom.id R)) (n : ℕ) :
    (m.comp m' : Mor F F'' (RingHom.id R)).pull n = (m'.pull n).comp (m.pull n) :=
  LinearMap.ext fun x => (CrystallineSemistableComparison.P.pull_comp m m' n x).1
end CrystallineSemistableComparison.B
