-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CatPieces.val_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:11:23.062141+00:00
-- url     : https://prove2.me/submissions/2a42bc50-f636-4da9-a3aa-09accbcf1e2c

import Mathlib
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_52.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CochainExt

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CatPieces
variable {R : Type} [CommRing R] {C : Type u} [Category.{v} C] (F : C ⥤ ModuleCat.{w} R)
  {ι : Type t} (c : C → ι)
variable {c}
variable {F}
namespace GlobalTheory.CompanionTheory.CatPieces
theorem _root_.solution {n : ℕ} (g : ∀ i, Cn ((ObjectProperty.ι (piece c i)) ⋙ F) n) {i j : ι} (e : i = j)
    (s : ComposableArrows C n) (h : ∀ k, piece c i (s.obj k)) (h' : ∀ k, piece c j (s.obj k)) :
    (g i (ObjectProperty.lift (piece c i) s h) : F.obj (s.obj (Fin.last n))) =
      g j (ObjectProperty.lift (piece c j) s h') := by
  subst e; rfl
end GlobalTheory.CompanionTheory.CatPieces
