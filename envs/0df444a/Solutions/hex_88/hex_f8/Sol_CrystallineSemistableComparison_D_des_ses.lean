-- Prove2me | solution 1 for CrystallineSemistableComparison.D.des_ses
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T17:55:41.436153+00:00
-- url     : https://prove2.me/submissions/de295475-d791-4c27-a7ca-9a7117973d60

import Mathlib
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_72.hex_5f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_ObFacts
import Definitions.hex_6e.hex_08.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_SemilinearOfAdditive
import Theorems.hex_60.hex_b5.Thm_CrystallineSemistableComparison_D_des_res
import Theorems.hex_65.hex_ae.Thm_CrystallineSemistableComparison_D_des_ses_nat
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory TensorProduct GroundTheory.PAdicHodge CrystallineSemistableComparison.CH
universe w v u v' u' v'' u''
open CrystallineSemistableComparison CrystallineSemistableComparison.D
universe w₁
namespace CrystallineSemistableComparison.D
theorem _root_.solution {R R₁ R₂ R₃ : Type} [CommRing R] [CommRing R₁] [CommRing R₂] [CommRing R₃] (σ₁ : R →+* R₁) (σ₂ : R →+* R₂) (σ₃ : R →+* R₃)
    {C : Type u} [Category.{v} C] {T : Type u'} [Category.{v'} T] (j : T ⥤ C)
    (F₁ : C ⥤ ModuleCat.{w} R₁) (F₂ : C ⥤ ModuleCat.{w} R₂) (F₃ : C ⥤ ModuleCat.{w} R₃)
    (α : ∀ A : C, F₁.obj A →+ F₂.obj A) (β : ∀ A : C, F₂.obj A →+ F₃.obj A)
    (hα : ∀ A (a : R) x, α A (σ₁ a • x) = σ₂ a • α A x) (hβ : ∀ A (a : R) x, β A (σ₂ a • x) = σ₃ a • β A x)
    (nα : ∀ {A B : C} (f : A ⟶ B) x, α B ((F₁.map f).hom x) = (F₂.map f).hom (α A x))
    (nβ : ∀ {A B : C} (f : A ⟶ B) x, β B ((F₂.map f).hom x) = (F₃.map f).hom (β A x))
    (hi : ∀ A, Function.Injective (α A)) (he : ∀ A, Function.Exact (α A) (β A)) (hs : ∀ A, Function.Surjective (β A)) (s : R) :
    (DesJ j F₁ (σ₁ s) → DesJ j F₃ (σ₃ s) → DesJ j F₂ (σ₂ (s ^ 3))) ∧
    (DesJ j F₂ (σ₂ s) → DesJ j F₃ (σ₃ s) → DesJ j F₁ (σ₁ (s ^ 3))) := by
  have key := des_ses_nat j (natRes σ₁ σ₂ F₁ F₂ α hα nα) (natRes σ₂ σ₃ F₂ F₃ β hβ nβ)
    (fun A x y h => hi A h) (fun A y => he A y) (fun A y => hs A y) s
  refine ⟨fun h1 h3 => ?_, fun h2 h3 => ?_⟩
  · exact (des_res σ₂ j F₂ (s ^ 3)).1 (key.1 ((des_res σ₁ j F₁ s).2 h1) ((des_res σ₃ j F₃ s).2 h3))
  · exact (des_res σ₁ j F₁ (s ^ 3)).1 (key.2 ((des_res σ₂ j F₂ s).2 h2) ((des_res σ₃ j F₃ s).2 h3))
end CrystallineSemistableComparison.D
