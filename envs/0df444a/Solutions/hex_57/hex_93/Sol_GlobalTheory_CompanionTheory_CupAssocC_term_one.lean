-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CupAssocC.term_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:10:14.863154+00:00
-- url     : https://prove2.me/submissions/2940825b-2ebd-4cb7-928e-9e941f225eff

import Mathlib
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_58.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CupAssocC

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Opposite CrystallineSemistableComparison CrystallineSemistableComparison.CH
universe w w' w'' t t' v u v' u' v'' u''
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CupAssocC
variable {R : Type} [CommRing R] {C : Type u} [Category.{v} C]
namespace GlobalTheory.CompanionTheory.CupAssocC
theorem _root_.solution (A : C ⥤ CommAlgCat.{w} R) {n : ℕ} (s : ComposableArrows C n)
    (g : Fin (0 + 1) → Fin (n + 1)) (hg : Monotone g) :
    term (modF A) s (fun s => (1 : A.obj (s.obj (Fin.last 0)))) g hg = (1 : A.obj (s.obj (Fin.last n))) :=
  map_one (A.map (s.map (homOfLE (Fin.le_last (g (Fin.last 0)))))).hom
end GlobalTheory.CompanionTheory.CupAssocC
