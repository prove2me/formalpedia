-- Prove2me | solution 1 for CrystallineSemistableComparison.D.des_semi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T16:36:50.096838+00:00
-- url     : https://prove2.me/submissions/6af88374-a42a-48f1-a370-2ae938a4a097

import Mathlib
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_72.hex_5f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_ObFacts
import Definitions.hex_6e.hex_08.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_SemilinearOfAdditive
import Theorems.hex_ef.hex_8c.Thm_CrystallineSemistableComparison_P_res_semilinear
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
theorem _root_.solution {R R' : Type} [CommRing R] [CommRing R'] (σ : R →+* R') {C : Type u} [Category.{v} C] {T : Type u'} [Category.{v'} T] (j : T ⥤ C)
    (F : C ⥤ ModuleCat.{w} R) (F' : C ⥤ ModuleCat.{w} R') (τ : ∀ A : C, F.obj A →+ F'.obj A)
    (hσ : ∀ A (a : R) x, τ A (a • x) = σ a • τ A x) (hb : ∀ A, Function.Bijective (τ A))
    (hn : ∀ {A B : C} (f : A ⟶ B) x, τ B ((F.map f).hom x) = (F'.map f).hom (τ A x)) (s : R) :
    DesJ j F s ↔ DesJ j F' (σ s) := by
  refine forall_congr' fun A => ?_
  let m : CH.Mor (CH.elF (CH.pts j A) (j ⋙ F)) (CH.elF (CH.pts j A) (j ⋙ F')) σ :=
    semiMor σ (CH.pts j A) (j ⋙ F) (j ⋙ F') (fun X => τ (j.obj X)) (fun X => hσ _) (fun f x => hn (j.map f) x)
  refine CrystallineSemistableComparison.P.res_semilinear m.hom (CH.ptsAug j F A) (CH.ptsAug j F' A) (semilinearOfAdditive σ (τ A) (hσ A)) s (hb A)
    (fun n => ⟨?_, ?_⟩) (fun x => ?_)
  · intro f g h
    funext t
    have h' : τ (j.obj (t.obj (Fin.last n)).1) (f t) = τ (j.obj (t.obj (Fin.last n)).1) (g t) := congrFun h t
    exact (hb _).1 h'
  · intro g
    exact ⟨fun t => Function.surjInv (hb (j.obj (t.obj (Fin.last n)).1)).2 (g t),
      funext fun t => Function.surjInv_eq (hb (j.obj (t.obj (Fin.last n)).1)).2 (g t)⟩
  · funext t
    exact hn _ x
end CrystallineSemistableComparison.D
