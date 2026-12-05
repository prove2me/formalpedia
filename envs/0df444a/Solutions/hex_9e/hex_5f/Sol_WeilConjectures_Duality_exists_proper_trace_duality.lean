-- Prove2me | solution 1 for WeilConjectures.Duality.exists_proper_trace_duality
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-05T12:16:30.618344+00:00
-- url     : https://prove2.me/submissions/f411e856-cc0c-4327-8c04-2cb46ee54b7a

import Mathlib
import Definitions.hex_cf.hex_1e.Def_WeilConjectures_Etale_FiniteLocalPresentation_FiniteLocalPresentationPullback
import Theorems.hex_f8.hex_4b.Thm_WeilConjectures_Duality_poincare_of_constructiblePoincare

set_option maxHeartbeats 400000

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Duality.exists_proper_trace_duality`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.PoincareDuality

namespace WeilConjectures.Duality

universe w v u

private theorem ext_comp_cancel_iso
    {C : Type u} [hCategory : Category.{v} C] [hAbelian : Abelian C]
    [hExt : HasExt.{w} C]
    {A B Bc Y Yc : C} (a : B ⟶ Bc) (m : Y ⟶ Yc) (mi : Yc ⟶ Y)
    (hm : m ≫ mi = 𝟙 Y) {r s n : ℕ} (h : r + s = n)
    (x : Ext A B r) (z : Ext Bc Y s) :
    (x.comp ((Ext.mk₀ a).comp (z.comp (Ext.mk₀ m) (add_zero s))
      (zero_add s)) h).comp (Ext.mk₀ mi) (add_zero n) =
        (x.comp (Ext.mk₀ a) (add_zero r)).comp z h := by
  simp only [Ext.comp_assoc_of_third_deg_zero, Ext.comp_assoc_of_second_deg_zero,
    Ext.mk₀_comp_mk₀, hm, Ext.comp_mk₀_id]

private theorem ext_postcomp_iso_bijective
    {C : Type u} [hCategory : Category.{v} C] [hAbelian : Abelian C]
    [hExt : HasExt.{w} C] {A Y Yc : C} (e : Y ≅ Yc) (n : ℕ) :
    Function.Bijective (fun x : Ext A Y n =>
      x.comp (Ext.mk₀ e.hom) (add_zero n)) := by
  refine ⟨fun a b hab => ?_, fun b =>
    ⟨b.comp (Ext.mk₀ e.inv) (add_zero n), ?_⟩⟩
  · have heq := congrArg (fun x => x.comp (Ext.mk₀ e.inv) (add_zero n)) hab
    simpa only [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀,
      Iso.hom_inv_id, Ext.comp_mk₀_id] using heq
  · simp only [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀,
      Iso.inv_hom_id, Ext.comp_mk₀_id]

private theorem ext_precomp_iso_bijective
    {C : Type u} [hCategory : Category.{v} C] [hAbelian : Abelian C]
    [hExt : HasExt.{w} C] {A B : C} (e : A ≅ B) (G : C) (n : ℕ) :
    Function.Bijective (fun x : Ext B G n =>
      (Ext.mk₀ e.hom).comp x (zero_add n)) := by
  refine ⟨fun x y hxy => ?_, fun y =>
    ⟨(Ext.mk₀ e.inv).comp y (zero_add n), ?_⟩⟩
  · have heq := congrArg (fun z => (Ext.mk₀ e.inv).comp z (zero_add n)) hxy
    simpa only [← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀,
      Iso.inv_hom_id, Ext.mk₀_id_comp] using heq
  · simp only [← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀,
      Iso.hom_inv_id, Ext.mk₀_id_comp]

private theorem finite_local_constant_of_iso
    {X : Scheme.{0}} {F G : SmallEtaleAbelianSheaf X}
    (e : F ≅ G) (hF : IsFiniteLocallyConstant F) : IsFiniteLocallyConstant G := by
  obtain ⟨P⟩ := hF
  exact ⟨{
    cover := P.cover
    «over» := P.over
    etale := P.etale
    coefficient := P.coefficient
    coefficient_finite := P.coefficient_finite
    pullbackIso := fun j =>
      (smallEtalePullback (P.cover.f j)).mapIso e.symm ≪≫ P.pullbackIso j }⟩

private theorem finite_local_constant_restriction
    {X Y : Scheme.{0}} (j : Y ⟶ X) [hEtale : Etale j]
    {F : SmallEtaleAbelianSheaf X} (hF : IsFiniteLocallyConstant F) :
    IsFiniteLocallyConstant ((restr j).obj F) := by
  obtain ⟨P⟩ := hF
  exact finite_local_constant_of_iso ((restrIsoPullback j).app F).symm
    ⟨WeilConjectures.Etale.FiniteLocalPresentation.baseChange P j⟩

private def restriction_iso_of_eq
    {A B : Scheme.{0}} {e f : A ⟶ B} [hEtaleE : Etale e] [hEtaleF : Etale f]
    (h : e = f) : restr e ≅ restr f := by
  subst h
  exact Iso.refl _

end WeilConjectures.Duality

open WeilConjectures WeilConjectures.Duality in

/-- Trace duality for a smooth proper variety -/
theorem _root_.solution
    (ell : ℕ) [hPrime : Fact ell.Prime]
    {K : Type} [hFieldK : Field K] [hAlgClosedK : IsAlgClosed K]
    (hEll : (ell : K) ≠ 0)
    {X : Scheme.{0}} (g : X ⟶ Spec (.of K)) [hProper : IsProper g]
    (hproj : WeilConjectures.TraceFormula.Additivity.LocallyProjective K g)
    (d : ℕ) [hSmooth : SmoothOfRelativeDimension d g] :
    ∃ Tr : SmallEtaleCohomology X (qSh ell X) (2 * d) →+ QlZl ell,
      ∀ F : SmallEtaleAbelianSheaf X, IsFiniteLocallyConstant F →
        (∃ N : ℕ, (ell ^ N) • 𝟙 F = 0) → ProperTraceDuality ell d Tr F := by
  let i : (⊥_ Scheme.{0}) ⟶ X := initialIsInitial.to X
  have hSmoothU : SmoothOfRelativeDimension d (jCompl i ≫ g) := by
    simpa only [zero_add] using
      (inferInstance : SmoothOfRelativeDimension (0 + d) (jCompl i ≫ g))
  let hSmoothComplement : SmoothOfRelativeDimension d (jCompl i ≫ g) := hSmoothU
  have hU : HasTraceDuality ell i d :=
    poincare_of_constructiblePoincare ell d K hEll X _ g i hproj
  obtain ⟨Tr, hTr⟩ := hU
  let hComplementIso : IsIso (jCompl i) := by
    rw [isIso_iff_isOpenImmersion_and_surjective]
    refine ⟨inferInstance, ⟨fun x => ?_⟩⟩
    have hx : x ∈ openCompl i := by
      show x ∉ Set.range i
      rintro ⟨z, hz⟩
      exact isEmptyElim z
    exact ⟨⟨x, hx⟩, by simp only [jCompl, Scheme.Opens.ι_apply]⟩
  let psi : X ⟶ (openCompl i).toScheme := inv (jCompl i)
  let eta : 𝟭 (SmallEtaleAbelianSheaf X) ≅ restr (jCompl i) ⋙ restr psi :=
    (restrIdIso X).symm ≪≫
      restriction_iso_of_eq (IsIso.inv_hom_id (jCompl i)).symm ≪≫
      restrCompIso psi (jCompl i)
  let eps : restr psi ⋙ restr (jCompl i) ≅
      𝟭 (SmallEtaleAbelianSheaf (openCompl i).toScheme) :=
    (restrCompIso (jCompl i) psi).symm ≪≫
      restriction_iso_of_eq (IsIso.hom_inv_id (jCompl i)) ≪≫ restrIdIso _
  let hRestrictionEquivalence : (restr (jCompl i)).IsEquivalence :=
    (CategoryTheory.Equivalence.mk (restr (jCompl i)) (restr psi) eta eps).isEquivalence_functor
  let L := shriek (jCompl i)
  let adj := shriekAdj (jCompl i)
  let hShriekEquivalence : L.IsEquivalence :=
    adj.isEquivalence_left_of_isEquivalence_right
  let eQ : (restr (jCompl i)).obj (qSh ell X) ≅ qSh ell (openCompl i).toScheme :=
    (restrIsoPullback (jCompl i)).app _ ≪≫ constIso (jCompl i) _
  let theta : L.obj (qSh ell (openCompl i).toScheme) ≅ qSh ell X :=
    L.mapIso eQ.symm ≪≫ asIso (adj.counit.app (qSh ell X))
  refine ⟨Tr.comp ((Ext.mk₀ theta.inv).postcomp _ (add_zero (2 * d))),
    fun F hF hN r s h => ?_⟩
  have hF' := finite_local_constant_restriction (jCompl i) hF
  have hN' : ∃ N : ℕ, (ell ^ N) • 𝟙 ((restr (jCompl i)).obj F) = 0 := by
    obtain ⟨N, hN⟩ := hN
    exact ⟨N, by rw [← CategoryTheory.Functor.map_id,
      ← CategoryTheory.Functor.map_nsmul, hN, CategoryTheory.Functor.map_zero]⟩
  let cF : L.obj ((restr (jCompl i)).obj F) ≅ F := asIso (adj.counit.app F)
  let beta : Ext ((restr (jCompl i)).obj F) (qSh ell (openCompl i).toScheme) s →
      Ext F (qSh ell X) s := fun y =>
    (Ext.mk₀ cF.inv).comp
      ((y.mapExactFunctor L).comp (Ext.mk₀ theta.hom) (add_zero s)) (zero_add s)
  have hbeta : Function.Bijective beta :=
    (ext_precomp_iso_bijective cF.symm (qSh ell X) s).comp
      ((ext_postcomp_iso_bijective theta s).comp
        (L.mapExt_bijective_of_preservesInjectiveObjects
          ((restr (jCompl i)).obj F) (qSh ell (openCompl i).toScheme) s))
  let P : SmallEtaleCohomology X F r →+
      SmallEtaleCohomology X (L.obj ((restr (jCompl i)).obj F)) r :=
    (Ext.mk₀ cF.inv).postcomp _ (add_zero r)
  have hP : Function.Bijective P := ext_postcomp_iso_bijective cF.symm r
  have hPc : Function.Bijective
      (fun phi : SmallEtaleCohomology X (L.obj ((restr (jCompl i)).obj F)) r →+ QlZl ell =>
        phi.comp P) := by
    refine ⟨fun phi phi' hphi => AddMonoidHom.ext fun x => ?_,
      fun phi => ⟨phi.comp ((Ext.mk₀ cF.hom).postcomp _ (add_zero r)),
        AddMonoidHom.ext fun x => ?_⟩⟩
    · obtain ⟨xp, rfl⟩ := hP.2 x
      exact DFunLike.congr_fun hphi xp
    · show phi ((x.comp (Ext.mk₀ cF.inv) (add_zero r)).comp
        (Ext.mk₀ cF.hom) (add_zero r)) = phi x
      rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀,
        Iso.inv_hom_id, Ext.comp_mk₀_id]
  refine (Function.Bijective.of_comp_iff _ hbeta).1 ?_
  convert hPc.comp (hTr _ hF' hN' r s h) using 1
  funext y
  refine AddMonoidHom.ext fun x => ?_
  simp only [Function.comp_apply, AddMonoidHom.comp_apply]
  exact congrArg Tr
    (ext_comp_cancel_iso cF.inv theta.hom theta.inv theta.hom_inv_id h x
      (y.mapExactFunctor L))
end

end
