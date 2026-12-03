-- Prove2me | solution 1 for CrystallineSemistableComparison.B.ClD.aug_act
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T09:06:48.185147+00:00
-- url     : https://prove2.me/submissions/8cba24d5-2b1a-4cd6-a660-6690f2142cb2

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
variable {m : ℕ} (G : NE m ⥤ ModuleCat.{w} R)
variable {G} {M : Type w'} [AddCommGroup M] [Module R M]
open CrystallineSemistableComparison.B.ClD
variable (D : ClD G M A)
namespace CrystallineSemistableComparison.B.ClD
theorem _root_.solution (a : A) (x : M) : clAct G D.ρ 0 a (aug G D.ε x) = aug G D.ε (D.ρ₀ a x) :=
  funext fun _ => (D.ερ _ a x).symm
end CrystallineSemistableComparison.B.ClD
