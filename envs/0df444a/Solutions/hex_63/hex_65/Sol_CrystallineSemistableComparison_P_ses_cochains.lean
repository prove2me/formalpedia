-- Prove2me | solution 1 for CrystallineSemistableComparison.P.ses_cochains
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T19:15:13.065433+00:00
-- url     : https://prove2.me/submissions/9e09c061-49cc-4388-8ec7-f9e6a2a64da5

import Mathlib
import Definitions.hex_74.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechAugRow
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_12.hex_58.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MemBoundariesZeroIff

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
open CrystallineSemistableComparison.CechClassBoundaries
namespace CrystallineSemistableComparison.P
theorem _root_.solution : ∀ {R : Type} [CommRing R] {C : Type u} [Category.{v} C] {F₁ F₂ F₃ : C ⥤ ModuleCat.{w} R} (α : F₁ ⟶ F₂) (β : F₂ ⟶ F₃), (∀ T, Function.Injective (α.app T).hom) → (∀ T, Function.Exact (α.app T).hom (β.app T).hom) → (∀ T, Function.Surjective (β.app T).hom) → (∀ n, Function.Injective ((Mor.ofNatTrans α).hom.f n)) ∧ (∀ n, Function.Exact ((Mor.ofNatTrans α).hom.f n) ((Mor.ofNatTrans β).hom.f n)) ∧ ∀ n, Function.Surjective ((Mor.ofNatTrans β).hom.f n) := by
  intro R _ C _ F₁ F₂ F₃ α β hi he hs
  refine ⟨fun n x y hxy => ?_, fun n y => ⟨fun hy => ?_, ?_⟩, fun n y => ?_⟩
  · funext s
    exact hi _ (congrFun hxy s)
  · refine ⟨fun s => ((he _ (y s)).1 (congrFun hy s)).choose, ?_⟩
    funext s
    exact ((he _ (y s)).1 (congrFun hy s)).choose_spec
  · rintro ⟨x, rfl⟩
    funext s
    exact (he _ _).2 ⟨_, rfl⟩
  · exact ⟨fun s => (hs _ (y s)).choose, funext fun s => (hs _ (y s)).choose_spec⟩
end CrystallineSemistableComparison.P
