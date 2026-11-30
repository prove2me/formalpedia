-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CatCohProd.cochain_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:11:12.273352+00:00
-- url     : https://prove2.me/submissions/9bc9defc-bb4b-418a-abf5-c8a593fa7d3c

import Mathlib
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_92.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PiHBijective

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CatCohProd
variable {R : Type} [CommRing R] {C : Type u} [Category.{v} C] {ι : Type w}
namespace GlobalTheory.CompanionTheory.CatCohProd
theorem _root_.solution (F : ι → (C ⥤ ModuleCat.{w} R)) (n : ℕ) {a b : Cn (piF F) n}
    (h : ∀ i, (piProj F i).pullC n a = (piProj F i).pullC n b) : a = b :=
  funext fun s => funext fun i => congrFun (h i) s
end GlobalTheory.CompanionTheory.CatCohProd
