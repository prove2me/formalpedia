-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CatPieces.cochain_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:15:23.270496+00:00
-- url     : https://prove2.me/submissions/b68ef052-92b2-4c9a-aef7-6eb9d395d1da

import Mathlib
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_52.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CochainExt
import Theorems.hex_e3.hex_29.Thm_GlobalTheory_CompanionTheory_CatPieces_glue_pullC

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
theorem _root_.solution (hc : ∀ {T T' : C}, (T ⟶ T') → c T = c T') {n : ℕ} {f f' : Cn F n}
    (h : ∀ i, (res F c i).pullC n f = (res F c i).pullC n f') : f = f' := by
  rw [← glue_pullC hc f, ← glue_pullC hc f']
  exact congrArg _ (funext h)
end GlobalTheory.CompanionTheory.CatPieces
