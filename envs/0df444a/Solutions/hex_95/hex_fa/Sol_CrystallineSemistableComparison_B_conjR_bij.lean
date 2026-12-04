-- Prove2me | solution 1 for CrystallineSemistableComparison.B.conjR_bij
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T11:04:18.924154+00:00
-- url     : https://prove2.me/submissions/3390c6ce-dd52-46db-8d95-e2eaac571007

import Mathlib
import Definitions.hex_8d.hex_1e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_XSmulSucc
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_72.hex_19.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_FCechLoc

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
variable {R : Type} [CommRing R] {A : Type} [CommRing A]
namespace CrystallineSemistableComparison.B
theorem _root_.solution {C : Type u} [Category.{v} C] (F : C ⥤ ModuleCat.{w} R) {X Y : C} (h : X = Y)
    (ρ : A →+* Module.End R (F.obj Y)) (a : A) (hb : Function.Bijective (ρ a)) :
    Function.Bijective (conjR F h ρ a) := by
  subst h; exact hb
end CrystallineSemistableComparison.B
