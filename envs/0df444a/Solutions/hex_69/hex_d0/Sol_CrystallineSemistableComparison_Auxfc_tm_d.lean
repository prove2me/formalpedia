-- Prove2me | solution 1 for CrystallineSemistableComparison.Auxfc.tm_d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T07:59:55.349382+00:00
-- url     : https://prove2.me/submissions/14b46435-9bc1-4ea7-ada4-aa91f3c3bcfe

import Mathlib
import Definitions.hex_74.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechAugRow
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_92.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PiHBijective
import Definitions.hex_52.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CochainExt
import Definitions.hex_ed.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ElementsBijectiveOfBijectiveAppStatement
import Definitions.hex_29.hex_60.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InitialObjectAugmentedResolutionStatement
import Definitions.hex_85.hex_8c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_FaceMapCompSuccAboveCastSucc
import Theorems.hex_24.hex_20.Thm_CrystallineSemistableComparison_Auxfc_Fmc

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
open GlobalTheory.CatH (face toLast)
universe w w' w'' t t' v u v' u' v'' u''
open CrystallineSemistableComparison CrystallineSemistableComparison.Auxfc
variable {R R' : Type} [CommRing R] [CommRing R'] {σ : R →+* R'} {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']
  {F : C ⥤ ModuleCat.{w} R} {F' : C' ⥤ ModuleCat.{w'} R'}
namespace CrystallineSemistableComparison.Auxfc
theorem _root_.solution (m' : Mor F F' σ) {G : C' ⥤ C} (η : G ⟶ m'.G) {n k : ℕ} (s : ComposableArrows C' n) (f : Cn F k)
    (a : Fin (k+2) → Fin (n+1)) (b : Fin (k+2) → Fin 2) (ha : Monotone a) (hb : Monotone b) :
    tm m' η s (d F k f) a b = ∑ i : Fin (k+2), (-1:ℤ)^(i:ℕ) • tm m' η s f (a ∘ i.succAbove) (b ∘ i.succAbove) := by
  have hs : ∀ i : Fin (k+2), Monotone (a ∘ i.succAbove) ∧ Monotone (b ∘ i.succAbove) := fun i =>
    ⟨ha.comp (Fin.strictMono_succAbove i).monotone, hb.comp (Fin.strictMono_succAbove i).monotone⟩
  unfold tm
  rw [dif_pos ⟨ha, hb⟩]
  simp only [dif_pos (hs _)]
  change m'.τ _ ((F.map _).hom (∑ i : Fin (k+2), (-1:ℤ)^(i:ℕ) • (F.map (toLast i (ch s ha hb ⋙ Th η))).hom (f (face i (ch s ha hb ⋙ Th η))))) = _
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, map_zsmul]
  erw [Fmc]
  congr 5
  change (Th η).map _ ≫ (Th η).map _ = _
  rw [← Functor.map_comp]
  congr 1
  apply Prod.ext
  · change s.map _ ≫ s.map _ = _
    rw [← s.map_comp]; rfl
  · apply Subsingleton.elim
end CrystallineSemistableComparison.Auxfc
