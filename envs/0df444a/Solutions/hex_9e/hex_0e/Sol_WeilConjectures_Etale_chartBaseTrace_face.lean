-- Prove2me | solution 1 for WeilConjectures.Etale.chartBaseTrace_face
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-05T07:42:24.736077+00:00
-- url     : https://prove2.me/submissions/f5756ade-5553-4d39-89b6-228deabc68c2

import Mathlib
import Theorems.hex_6f.hex_e8.Thm_WeilConjectures_Etale_chartBaseTrace_indep
import Theorems.hex_56.hex_79.Thm_WeilConjectures_Etale_genTransition_open_counit
import Theorems.hex_ec.hex_4a.Thm_WeilConjectures_Etale_chartBaseTrace_face_unfolded
import Theorems.hex_cc.hex_da.Thm_WeilConjectures_Etale_shriek_transition_comp_assoc

set_option maxHeartbeats 400000

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.chartBaseTrace_face`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

set_option Elab.async false

set_option linter.style.haveILetI false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK


namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

set_option backward.isDefEq.respectTransparency.types false in

set_option backward.isDefEq.respectTransparency.types false in

private theorem modelTraceLevels_app (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K] (hℓ : (ℓ : K) ≠ 0)
    (d : ℕ) {W : Scheme.{0}} {f : W ⟶ Spec (.of K)} (c : Model f) (hc : LocallyProjective K c.p)
    (u : W ⟶ Spec (.of (MvPolynomial (Fin d) K))) [Flat u] [LocallyOfFinitePresentation u] [LocallyQuasiFinite u]
    [TopologicalSpace.NoetherianSpace W]
    (hu : u ≫ Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin d) K))) = f)
    (a : Model u) [IsFinite a.p] (ha : LocallyProjective K a.p) (ν : ℕ) :
    (modelTraceLevels ℓ hℓ d c hc u hu a ha).app ν =
      @CategoryStruct.comp _ _ _
        ((terminalEvaluation (Spec (.of K))).obj ((CurveTr.Dsh ℓ W ⋙ higher c (2 * d)).obj ν)) _
        ((cohomologyAsHigherSectionsNatIso c.p (2 * d)).hom.app ((shriek c.j).obj ((CurveTr.Dsh ℓ W).obj ν)))
        ((terminalEvaluation (Spec (.of K))).map ((relativeChartAt ℓ hℓ K d u a ha
          (relativePolynomialModel K K d) (relativePolynomialModel_locallyProjective K K d) hu c hc).app ν) ≫
        (pointConstantSectionsNatIso K).hom.app ((CurveTr.Lseq ℓ).obj ν)) := by
  simp only [modelTraceLevels, NatTrans.comp_app, Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app,
    Iso.trans_hom, Iso.symm_hom, Functor.associator_inv_app, Functor.associator_hom_app,
    Functor.whiskerRight_app, Functor.rightUnitor_hom_app, Category.id_comp, Category.comp_id]
  rfl

private theorem face_K (ℓ : ℕ) [Fact ℓ.Prime] {W' W U P : Scheme.{0}} (b : W' ⟶ W) [IsOpenImmersion b]
    (ι : W ⟶ U) [IsOpenImmersion ι] (j : U ⟶ P) [IsOpenImmersion j] (ν : ℕ) :
    (shriek j).map (genTransition ι b (Lam.{0} ℓ ν)) ≫ (shriekCompIso ι j).inv.app ((CurveTr.Dsh ℓ W).obj ν) =
      (shriekCompIso (b ≫ ι) j).inv.app ((CurveTr.Dsh ℓ W').obj ν) ≫
        ((eqToHom (by simp only [Category.assoc]) : shriek ((b ≫ ι) ≫ j) ⟶ shriek (b ≫ ι ≫ j)).app
            ((CurveTr.Dsh ℓ W').obj ν) ≫
          (shriekCompIso b (ι ≫ j)).hom.app ((CurveTr.Dsh ℓ W').obj ν)) ≫
        (shriek (ι ≫ j)).map ((higherDirectImageZeroIso (𝟙 W) ≪≫ smallEtalePushforwardId W).inv.app
            ((shriek b).obj ((CurveTr.Dsh ℓ W').obj ν)) ≫ (openCounitLevels ℓ b).app ν) := by
  rw [(genTransition_open_counit ℓ ι b).2.2 ν]
  exact WeilConjectures.Etale.shriek_transition_comp_assoc b ι j ((CurveTr.Dsh ℓ W').obj ν) ((CurveTr.Dsh ℓ W).obj ν) _

set_option backward.isDefEq.respectTransparency.types false in

private theorem modelTrace_face (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K] (hℓ : (ℓ : K) ≠ 0)
    (d : ℕ) {W W' : Scheme.{0}} [TopologicalSpace.NoetherianSpace W] [TopologicalSpace.NoetherianSpace W']
    (b : W' ⟶ W) [IsOpenImmersion b] {f : W ⟶ Spec (.of K)} (c : Model f) (hc : LocallyProjective K c.p)
    (hdf : ∀ s : Spec (.of K), topologicalKrullDim ↥(f.base ⁻¹' {s}) ≤ d)
    (u : W ⟶ Spec (.of (MvPolynomial (Fin d) K))) [Flat u] [LocallyOfFinitePresentation u] [LocallyQuasiFinite u]
    (hu : u ≫ Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin d) K))) = f)
    (a : Model u) [IsFinite a.p] (ha : LocallyProjective K a.p) (ν : ℕ)
    (hfc : (b ≫ c.j) ≫ c.p = b ≫ f)
    [Flat (@CategoryStruct.comp _ _ W' W (Spec (.of (MvPolynomial (Fin d) K))) b u)] [LocallyOfFinitePresentation (@CategoryStruct.comp _ _ W' W (Spec (.of (MvPolynomial (Fin d) K))) b u)]
    [LocallyQuasiFinite (@CategoryStruct.comp _ _ W' W (Spec (.of (MvPolynomial (Fin d) K))) b u)]
    (hu' : (@CategoryStruct.comp _ _ W' W (Spec (.of (MvPolynomial (Fin d) K))) b u) ≫ Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin d) K))) = b ≫ f)
    (hfa : (b ≫ a.j) ≫ a.p = (@CategoryStruct.comp _ _ W' W (Spec (.of (MvPolynomial (Fin d) K))) b u)) [IsFinite ({ P := a.P, j := b ≫ a.j, p := a.p, fac := hfa } : Model (@CategoryStruct.comp _ _ W' W (Spec (.of (MvPolynomial (Fin d) K))) b u)).p] :
    (Sheaf.functorH.{1, 1} (smallEtaleSiteTopology c.P) (2 * d)).map
          (((shriekCompIso b c.j).hom.app ((CurveTr.Dsh ℓ W').obj ν)) ≫ (shriek c.j).map (((higherDirectImageZeroIso (𝟙 W) ≪≫ smallEtalePushforwardId W).inv.app ((shriek b).obj ((CurveTr.Dsh ℓ W').obj ν))) ≫ (openCounitLevels ℓ b).app ν)) ≫
        (modelTraceLevels ℓ hℓ d c hc u hu a ha).app ν =
      (modelTraceLevels ℓ hℓ d ({ P := c.P, j := b ≫ c.j, p := c.p, fac := hfc } : Model (b ≫ f)) hc (@CategoryStruct.comp _ _ W' W (Spec (.of (MvPolynomial (Fin d) K))) b u) hu' ({ P := a.P, j := b ≫ a.j, p := a.p, fac := hfa } : Model (@CategoryStruct.comp _ _ W' W (Spec (.of (MvPolynomial (Fin d) K))) b u)) ha).app ν := by
  rw [modelTraceLevels_app, modelTraceLevels_app]
  dsimp only
  have hk := (WeilConjectures.Etale.chartBaseTrace_face_unfolded ℓ hℓ d b c hc hdf u hu a ha ν hfc hu' hfa)
  exact hk

private theorem eqToHom_comp_eq_of_heq {𝒜 : Type*} [Category 𝒜] {X Y Z : 𝒜} (h : X = Y) {A : Y ⟶ Z} {B : X ⟶ Z}
    (hAB : HEq A B) : eqToHom h ≫ A = B := by
  subst h
  rw [eqToHom_refl, Category.id_comp]
  exact eq_of_heq hAB

private theorem model_mk_congr {W S : Scheme.{0}} {f : W ⟶ S} (P : Scheme.{0}) (j₁ j₂ : W ⟶ P) (hj : j₁ = j₂)
    [i₁ : IsOpenImmersion j₁] [i₂ : IsOpenImmersion j₂] (p : P ⟶ S) [IsProper p] (f₁ : j₁ ≫ p = f)
    (f₂ : j₂ ≫ p = f) :
    ({ P := P, j := j₁, p := p, fac := f₁ } : Model f) = { P := P, j := j₂, p := p, fac := f₂ } := by
  subst hj
  rfl

set_option backward.isDefEq.respectTransparency.types false in

private theorem modelTrace_face_var (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K] (hℓ : (ℓ : K) ≠ 0)
    (d : ℕ) {W W' : Scheme.{0}} [TopologicalSpace.NoetherianSpace W] [TopologicalSpace.NoetherianSpace W']
    (b : W' ⟶ W) [IsOpenImmersion b] {f : W ⟶ Spec (.of K)} (c : Model f) (hc : LocallyProjective K c.p)
    (hdf : ∀ s : Spec (.of K), topologicalKrullDim ↥(f.base ⁻¹' {s}) ≤ d)
    (u : W ⟶ Spec (.of (MvPolynomial (Fin d) K))) [Flat u] [LocallyOfFinitePresentation u] [LocallyQuasiFinite u]
    (hu : u ≫ Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin d) K))) = f)
    (a : Model u) [IsFinite a.p] (ha : LocallyProjective K a.p) (ν : ℕ)
    {fW : W' ⟶ Spec (.of K)} (hfW : b ≫ f = fW) (cW : Model fW) (hfc : (b ≫ c.j) ≫ c.p = fW)
    (hcW : cW = { P := c.P, j := b ≫ c.j, p := c.p, fac := hfc }) (hcW' : LocallyProjective K cW.p)
    (uW : W' ⟶ Spec (.of (MvPolynomial (Fin d) K))) [Flat uW] [LocallyOfFinitePresentation uW]
    [LocallyQuasiFinite uW] (huW : (@CategoryStruct.comp _ _ W' W (Spec (.of (MvPolynomial (Fin d) K))) b u) = uW)
    (hufW : uW ≫ Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin d) K))) = fW) (aW : Model uW)
    (hfa : (b ≫ a.j) ≫ a.p = uW) (haW : aW = { P := a.P, j := b ≫ a.j, p := a.p, fac := hfa }) [IsFinite aW.p]
    (haW' : LocallyProjective K aW.p)
    (hobj : (Sheaf.functorH.{1, 1} (smallEtaleSiteTopology cW.P) (2 * d)).obj ((shriek cW.j).obj ((CurveTr.Dsh ℓ W').obj ν)) =
      (Sheaf.functorH.{1, 1} (smallEtaleSiteTopology c.P) (2 * d)).obj ((shriek (b ≫ c.j)).obj ((CurveTr.Dsh ℓ W').obj ν))) :
    eqToHom hobj ≫ (Sheaf.functorH.{1, 1} (smallEtaleSiteTopology c.P) (2 * d)).map
          (((shriekCompIso b c.j).hom.app ((CurveTr.Dsh ℓ W').obj ν)) ≫ (shriek c.j).map (((higherDirectImageZeroIso (𝟙 W) ≪≫ smallEtalePushforwardId W).inv.app ((shriek b).obj ((CurveTr.Dsh ℓ W').obj ν))) ≫ (openCounitLevels ℓ b).app ν)) ≫
        (modelTraceLevels ℓ hℓ d c hc u hu a ha).app ν =
      (modelTraceLevels ℓ hℓ d cW hcW' uW hufW aW haW').app ν := by
  subst hfW huW
  subst hcW haW
  have e1 : hc = hcW' := rfl
  subst e1
  have e2 : ha = haW' := rfl
  subst e2
  exact eqToHom_comp_eq_of_heq hobj (heq_of_eq (modelTrace_face ℓ hℓ d b c hc hdf u hu a ha ν hfc hufW hfa))

private theorem eqToHom_map_shriek {W P : Scheme.{0}} {𝒜 D : Type*} [Category 𝒜] [Category D]
    (HP : SmallEtaleAbelianSheaf P ⥤ 𝒜) (G : D ⥤ SmallEtaleAbelianSheaf W) {m₁ m₂ : W ⟶ P} (h : m₁ = m₂)
    [i₁ : Etale m₁] [i₂ : Etale m₂] (x : D) (T : shriek m₁ = shriek m₂)
    (e : HP.obj ((shriek m₁).obj (G.obj x)) = HP.obj ((shriek m₂).obj (G.obj x))) :
    eqToHom e = HP.map ((eqToHom T).app (G.obj x)) := by
  subst h
  simp

private theorem main_chase {𝒞 𝒜 : Type*} [Category 𝒞] [Category 𝒜] (HP : 𝒞 ⥤ 𝒜)
    {Y₀ Y₁ XW X₁ X₂ Xb : 𝒞} {A : 𝒜} (g : Y₀ ⟶ Y₁) (α : Y₁ ⟶ XW) (β : Y₀ ⟶ X₁) (T : X₁ ⟶ X₂) (τ : X₂ ⟶ Xb)
    (ζκ : Xb ⟶ XW) (tr : HP.obj XW ⟶ A) (tr₁ : HP.obj X₁ ⟶ A) (ε : HP.obj X₁ ⟶ HP.obj X₂)
    (hK : g ≫ α = β ≫ (T ≫ τ) ≫ ζκ) (hε : ε = HP.map T)
    (hface : ε ≫ HP.map (τ ≫ ζκ) ≫ tr = tr₁) :
    HP.map g ≫ HP.map α ≫ tr = HP.map β ≫ tr₁ := by
  rw [← hface, hε, ← HP.map_comp_assoc, hK]
  simp only [Functor.map_comp, Category.assoc]

set_option backward.isDefEq.respectTransparency.types false in

/-- Faces of the chart base traces -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K] (hℓ : (ℓ : K) ≠ 0)
    (d : ℕ) {U P W W' : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j] (p : P ⟶ Spec (.of K)) [IsProper p]
    (hp : LocallyProjective K p) [SmoothOfRelativeDimension d (j ≫ p)] (ι : W ⟶ U) [IsOpenImmersion ι]
    (b : W' ⟶ W) [IsOpenImmersion b] (D : ChartDatum K d j p ι) (D' : ChartDatum K d j p (b ≫ ι)) (ν : ℕ) :
    (compactH j (2 * d)).map (genTransition ι b (Lam.{0} ℓ ν)) ≫ chartBaseTrace ℓ hℓ d j p hp ι D ν =
      chartBaseTrace ℓ hℓ d j p hp (b ≫ ι) D' ν := by
  rw [chartBaseTrace_indep ℓ hℓ d j p hp (b ≫ ι) D' (D.restrict b) ν]
  haveI : TopologicalSpace.NoetherianSpace W := D.noeth
  haveI : TopologicalSpace.NoetherianSpace W' := (D.restrict b).noeth
  haveI : SmoothOfRelativeDimension d (ι ≫ j ≫ p) := by
    have h0 : SmoothOfRelativeDimension (0 + d) (ι ≫ j ≫ p) := inferInstance
    rwa [zero_add] at h0
  have hdf : ∀ s : Spec (.of K), topologicalKrullDim ↥((ι ≫ j ≫ p).base ⁻¹' {s}) ≤ d :=
    fun s => SmoothOfRelativeDimension.topologicalKrullDim_preimage_singleton_le (ι ≫ j ≫ p) d s
  have hobj : (Sheaf.functorH.{1, 1} (smallEtaleSiteTopology P) (2 * d)).obj ((shriek ((b ≫ ι) ≫ j)).obj ((CurveTr.Dsh ℓ W').obj ν)) =
      (Sheaf.functorH.{1, 1} (smallEtaleSiteTopology P) (2 * d)).obj ((shriek (b ≫ ι ≫ j)).obj ((CurveTr.Dsh ℓ W').obj ν)) := by simp only [Category.assoc]
  have hface := modelTrace_face_var ℓ hℓ d b (canonicalModel j p ι) hp hdf D.u D.hu D.a D.ha ν
    (fW := (b ≫ ι) ≫ j ≫ p) (Category.assoc b ι (j ≫ p)).symm (canonicalModel j p (b ≫ ι))
    (Category.assoc b ι (j ≫ p)).symm (model_mk_congr P _ _ (Category.assoc b ι j) p _ _) hp
    (D.restrict b).u rfl (D.restrict b).hu (D.restrict b).a (D.restrict b).a.fac rfl (D.restrict b).ha hobj
  unfold chartBaseTrace chartBaseLevels
  have hk := (main_chase (Sheaf.functorH.{1, 1} (smallEtaleSiteTopology P) (2 * d))
    ((shriek j).map (genTransition ι b (Lam.{0} ℓ ν)))
    ((shriekCompIso ι j).inv.app ((CurveTr.Dsh ℓ W).obj ν))
    ((shriekCompIso (b ≫ ι) j).inv.app ((CurveTr.Dsh ℓ W').obj ν))
    ((eqToHom (by simp only [Category.assoc]) : shriek ((b ≫ ι) ≫ j) ⟶ shriek (b ≫ ι ≫ j)).app ((CurveTr.Dsh ℓ W').obj ν))
    ((shriekCompIso b (ι ≫ j)).hom.app ((CurveTr.Dsh ℓ W').obj ν))
    ((shriek (ι ≫ j)).map ((higherDirectImageZeroIso (𝟙 W) ≪≫ smallEtalePushforwardId W).inv.app ((shriek b).obj ((CurveTr.Dsh ℓ W').obj ν)) ≫ (openCounitLevels ℓ b).app ν))
    ((modelTraceLevels ℓ hℓ d (canonicalModel j p ι) hp D.u D.hu D.a D.ha).app ν)
    ((modelTraceLevels ℓ hℓ d (canonicalModel j p (b ≫ ι)) hp (D.restrict b).u (D.restrict b).hu (D.restrict b).a
      (D.restrict b).ha).app ν)
    (eqToHom hobj)
    (face_K ℓ b ι j ν)
    (eqToHom_map_shriek (Sheaf.functorH.{1, 1} (smallEtaleSiteTopology P) (2 * d)) (CurveTr.Dsh ℓ W') (Category.assoc b ι j) ν _ hobj)
    hface)
  exact hk

end WeilConjectures.Etale
end

end
