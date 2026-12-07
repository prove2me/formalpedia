-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.CatCohProd.pull_tup
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:28:30.82028+00:00
-- url     : https://prove2.me/submissions/801ae161-a89e-4218-9d08-3fd7c1bdda77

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
theorem solution (F : ι → (C ⥤ ModuleCat.{w} R)) (n : ℕ) (g : ∀ i, Cn (F i) n) (i : ι) :
    (piProj F i).pullC n (tup F n g) = g i := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
