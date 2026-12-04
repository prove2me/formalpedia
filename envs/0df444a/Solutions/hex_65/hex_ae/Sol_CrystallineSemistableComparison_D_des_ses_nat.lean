-- Prove2me | solution 1 for CrystallineSemistableComparison.D.des_ses_nat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T17:44:19.904346+00:00
-- url     : https://prove2.me/submissions/53aaf38a-d4a5-4ddd-875b-80c768a17d8d

import Mathlib
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_72.hex_5f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_ObFacts
import Definitions.hex_6e.hex_08.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_SemilinearOfAdditive
import Theorems.hex_58.hex_a5.Thm_CrystallineSemistableComparison_D_ptsAug_d
import Theorems.hex_9f.hex_c0.Thm_CrystallineSemistableComparison_Auxfi_ptsAug_d
import Theorems.hex_09.hex_ba.Thm_CrystallineSemistableComparison_P_res_2of3
import Theorems.hex_63.hex_65.Thm_CrystallineSemistableComparison_P_ses_cochains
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
theorem _root_.solution {R : Type} [CommRing R] {C : Type u} [Category.{v} C] {T : Type u'} [Category.{v'} T] (j : T ⥤ C)
    {G₁ G₂ G₃ : C ⥤ ModuleCat.{w} R} (α : G₁ ⟶ G₂) (β : G₂ ⟶ G₃)
    (hi : ∀ A, Function.Injective (α.app A).hom) (he : ∀ A, Function.Exact (α.app A).hom (β.app A).hom)
    (hs : ∀ A, Function.Surjective (β.app A).hom) (s : R) :
    (DesJ j G₁ s → DesJ j G₃ s → DesJ j G₂ (s ^ 3)) ∧ (DesJ j G₂ s → DesJ j G₃ s → DesJ j G₁ (s ^ 3)) := by
  have key : ∀ A : C,
      ((CH.cx (CH.elF (CH.pts j A) (j ⋙ G₁))).ResUpTo s (CH.ptsAug j G₁ A) →
        (CH.cx (CH.elF (CH.pts j A) (j ⋙ G₃))).ResUpTo s (CH.ptsAug j G₃ A) →
        (CH.cx (CH.elF (CH.pts j A) (j ⋙ G₂))).ResUpTo (s ^ 3) (CH.ptsAug j G₂ A)) ∧
      ((CH.cx (CH.elF (CH.pts j A) (j ⋙ G₂))).ResUpTo s (CH.ptsAug j G₂ A) →
        (CH.cx (CH.elF (CH.pts j A) (j ⋙ G₃))).ResUpTo s (CH.ptsAug j G₃ A) →
        (CH.cx (CH.elF (CH.pts j A) (j ⋙ G₁))).ResUpTo (s ^ 3) (CH.ptsAug j G₁ A)) := by
    intro A
    let a := Functor.whiskerLeft (CategoryOfElements.π (CH.pts j A)) (Functor.whiskerLeft j α)
    let b := Functor.whiskerLeft (CategoryOfElements.π (CH.pts j A)) (Functor.whiskerLeft j β)
    obtain ⟨h1, h2, h3⟩ := CrystallineSemistableComparison.P.ses_cochains a b (fun X => hi _) (fun X => he _) (fun X => hs _)
    obtain ⟨k1, k2, -⟩ := CrystallineSemistableComparison.P.res_2of3 _ _ h1 h2 h3 (α.app A).hom (β.app A).hom (hi A) (he A) (hs A)
      (CH.ptsAug j G₁ A) (CH.ptsAug j G₂ A) (CH.ptsAug j G₃ A)
      (fun x => funext fun t => (congrArg (fun φ => ModuleCat.Hom.hom φ x) (α.naturality (t.obj (Fin.last 0)).2)).symm)
      (fun x => funext fun t => (congrArg (fun φ => ModuleCat.Hom.hom φ x) (β.naturality (t.obj (Fin.last 0)).2)).symm)
      (fun x => ptsAug_d j G₂ A x) s
    exact ⟨k1, k2⟩
  exact ⟨fun h1 h3 A => (key A).1 (h1 A) (h3 A), fun h2 h3 A => (key A).2 (h2 A) (h3 A)⟩
end CrystallineSemistableComparison.D
