-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CatPieces.pullC_glue
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:15:41.9346+00:00
-- url     : https://prove2.me/submissions/6da1abc6-6ed9-416f-bd50-1e1c125c5ac1

import Mathlib
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_52.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CochainExt
import Theorems.hex_5d.hex_37.Thm_GlobalTheory_CompanionTheory_CatPieces_val_congr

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
theorem _root_.solution (hc : ∀ {T T' : C}, (T ⟶ T') → c T = c T') {n : ℕ}
    (g : ∀ i, Cn ((ObjectProperty.ι (piece c i)) ⋙ F) n) (i : ι) :
    (res F c i).pullC n (glue hc g) = g i := by
  funext s
  have hi : ∀ k, piece c i ((s ⋙ ObjectProperty.ι (piece c i)).obj k) := fun k => (s.obj k).property
  exact val_congr g (hi 0) (s ⋙ ObjectProperty.ι (piece c i)) _ hi
end GlobalTheory.CompanionTheory.CatPieces
