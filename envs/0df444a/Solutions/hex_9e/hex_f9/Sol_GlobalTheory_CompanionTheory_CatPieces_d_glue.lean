-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CatPieces.d_glue
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:22:03.076923+00:00
-- url     : https://prove2.me/submissions/cd8a4797-0b32-4e99-b39f-ba35ca0da7af

import Mathlib
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_52.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CochainExt
import Theorems.hex_79.hex_e1.Thm_GlobalTheory_CompanionTheory_CatPieces_pullC_glue
import Theorems.hex_86.hex_f0.Thm_GlobalTheory_CompanionTheory_CatPieces_cochain_ext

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
    (g : ∀ i, Cn ((ObjectProperty.ι (piece c i)) ⋙ F) n) :
    d F n (glue hc g) = glue hc (fun i => d _ n (g i)) := by
  refine cochain_ext hc fun i => ?_
  rw [← Mor.d_pullC, pullC_glue, pullC_glue]
end GlobalTheory.CompanionTheory.CatPieces
