-- Prove2me | solution 1 for UpperTheory.Ru.crystallineComparison.emb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:32:29.291555+00:00
-- url     : https://prove2.me/submissions/d7e7d802-795d-4957-a101-37400b032bfd

import Definitions.hex_13.hex_48.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_ZeroPull
import Definitions.hex_ae.hex_30.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_AddIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open CategoryTheory Opposite
namespace UpperTheory.Ru.crystallineComparison
variable {C : Type 1} [Category.{0} C]
private theorem add_iff (Pa : Parts C) (F : Coef C) :
    Pa.Add F ↔ Presheaf.IsSheaf (Jt Pa) (unopUnop C ⋙ F) := by
  rw [Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget AddCommGrpCat.{1}),
    isSheaf_iff_isSheaf_of_type, Presieve.isSheaf_coverage]
  constructor
  · rintro h X R ⟨S, hS, rfl⟩
    refine (Presieve.isSheafFor_arrows_iff _ _).2 fun x _ => ?_
    obtain ⟨t, ht⟩ := (h _ S hS).2 x
    exact ⟨t, fun i => congrFun ht i,
      fun t' ht' => (h _ S hS).1 (funext fun i => (ht' i).trans (congrFun ht i).symm)⟩
  · intro h A S hS
    have arrows : ∀ {X : C} (S : Fam X), Pa.Cov S → ∀ x : ∀ i, F.obj (S.B i),
        Presieve.Arrows.Compatible ((unopUnop C ⋙ F) ⋙ forget AddCommGrpCat.{1})
          (fun i => (S.f i).op) x → ∃! t, ∀ i, (F.map (S.f i)).hom t = x i :=
      fun {X} S hS x hx =>
        (Presieve.isSheafFor_arrows_iff _ _).1 (h (X := op X) (pre S) ⟨S, hS, rfl⟩) x hx
    have sub : ∀ X : C, Pa.Cov (⟨Empty, fun e => e.elim, fun e => e.elim⟩ : Fam X) →
        Subsingleton (F.obj X) := fun X hX => ⟨fun a b =>
      (arrows _ hX (fun e => e.elim) (fun e => e.elim)).unique (fun e => e.elim) (fun e => e.elim)⟩
    have compat : ∀ x : ∀ i, F.obj (S.B i),
        Presieve.Arrows.Compatible ((unopUnop C ⋙ F) ⋙ forget AddCommGrpCat.{1})
          (fun i => (S.f i).op) x := by
      intro x i j Z gi gj e
      have e' : S.f i ≫ gi.unop = S.f j ≫ gj.unop := congrArg Quiver.Hom.unop e
      by_cases hij : i = j
      · subst hij
        have : gi.unop = gj.unop := (Pa.epi S hS i).left_cancellation _ _ e'
        rw [Quiver.Hom.unop_inj this]
      · have := sub _ (Pa.disj S hS hij gi.unop gj.unop e')
        exact Subsingleton.elim (α := F.obj Z.unop) _ _
    constructor
    · intro a b hab
      exact (arrows S hS _ (compat fun i => (F.map (S.f i)).hom a)).unique (fun i => rfl)
        (fun i => (congrFun hab i).symm)
    · intro x
      obtain ⟨t, ht, -⟩ := arrows S hS x (compat x)
      exact ⟨t, funext ht⟩
private theorem enough (Pa : Parts C) : EnoughInjectives (Sheaf (Jt Pa) AddCommGrpCat.{1}) :=
  haveI : EssentiallySmall.{1} Cᵒᵖ := essentiallySmall_of_small_of_locallySmall _
  haveI : IsGrothendieckAbelian.{1} (Sheaf (Jt Pa) AddCommGrpCat.{1}) :=
    Sheaf.isGrothendieckAbelian_of_essentiallySmall _ _
  inferInstance
end UpperTheory.Ru.crystallineComparison
end
end

set_option autoImplicit false
noncomputable section
open CategoryTheory Opposite
open UpperTheory.Ru.crystallineComparison
namespace UpperTheory.Ru.crystallineComparison
theorem _root_.solution :
    UpperTheory.Ru.crystallineComparison.Emb := by
  intro C _ Pa F hF
  haveI := enough Pa
  let Fs : Sheaf (Jt Pa) AddCommGrpCat.{1} := ⟨unopUnop C ⋙ F, (add_iff Pa F).1 hF⟩
  let I := Injective.under Fs
  let G := (sheafToPresheaf (Jt Pa) AddCommGrpCat.{1}).obj I
  have hG : Presheaf.IsSheaf (Jt Pa) G := I.property
  haveI inj : Injective G :=
    Injective.injective_of_adjoint (sheafificationAdjunction (Jt Pa) AddCommGrpCat.{1}) I
  let m := (sheafToPresheaf (Jt Pa) AddCommGrpCat.{1}).map (Injective.ι Fs)
  have hm : Mono m := inferInstance
  refine ⟨opOp C ⋙ G, { app := fun X => m.app (op (op X)), naturality := fun X Y f => m.naturality f.op.op }, ?_, ?_, ?_⟩
  · rw [NatTrans.mono_iff_mono_app]
    intro X
    exact (NatTrans.mono_iff_mono_app m).1 hm _
  · exact Injective.injective_of_adjoint
      ((opOpEquivalence C).congrLeft (E := AddCommGrpCat.{1})).symm.toAdjunction G
  · exact (add_iff Pa _).2 hG
end UpperTheory.Ru.crystallineComparison
