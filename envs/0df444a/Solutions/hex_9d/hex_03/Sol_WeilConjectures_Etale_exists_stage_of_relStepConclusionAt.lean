-- Prove2me | solution 1 for WeilConjectures.Etale.exists_stage_of_relStepConclusionAt
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T18:49:45.993165+00:00
-- url     : https://prove2.me/submissions/677f1c96-ff5e-4c2a-b0a9-dd66220f642c

import Mathlib
import Definitions.hex_c3.hex_a4.Def_WeilConjectures_Etale_RSL_RelStepConclusionAt
import Theorems.hex_74.hex_d6.Thm_WeilConjectures_Etale_exists_stage_etale_nbhd
import Theorems.hex_20.hex_d8.Thm_WeilConjectures_Etale_higher_shriekGenMap_baseChange
import Theorems.hex_51.hex_ed.Thm_WeilConjectures_Etale_refine_shriekGenMap

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.exists_stage_of_relStepConclusionAt`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale WeilConjectures.Etale WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.FundSucc WeilConjectures.P1Proper.ElemFib

namespace WeilConjectures.Etale

namespace RSLs1

open WeilConjectures.CurveTrace.ParallelComponents.Pasting (shriekCartesianIso)

private theorem exists_bc {X T T₁ T₂ : Scheme.{0}} (f : X ⟶ T) (g₁ : T₁ ⟶ T) (v : T₂ ⟶ T₁)
    (g₂ : T₂ ⟶ T) (hg : g₂ = v ≫ g₁) :
    ∃ i : pullback f g₂ ⟶ pullback f g₁,
      IsPullback i (pullback.snd f g₂) (pullback.snd f g₁) v ∧
        i ≫ pullback.fst f g₁ = pullback.fst f g₂ := by
  subst hg
  exact ⟨pullback.lift (pullback.fst f (v ≫ g₁)) (pullback.snd f (v ≫ g₁) ≫ v)
      (by rw [pullback.condition, Category.assoc]),
    IsPullback.of_right (by rw [pullback.lift_fst]; exact IsPullback.of_hasPullback f (v ≫ g₁))
      (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback f g₁), pullback.lift_fst _ _ _⟩

private theorem isPullback_iter {W₀ W X T S : Scheme.{0}} (f₁ : W₀ ⟶ W) (f₂ : W ⟶ X)
    (f₃ : X ⟶ T) (g : S ⟶ T) :
    IsPullback (pullback.fst f₁ (pullback.fst f₂ (pullback.fst f₃ g)))
      ((pullback.snd f₁ (pullback.fst f₂ (pullback.fst f₃ g)) ≫
        pullback.snd f₂ (pullback.fst f₃ g)) ≫ pullback.snd f₃ g) ((f₁ ≫ f₂) ≫ f₃) g :=
  ((IsPullback.of_hasPullback _ _).paste_vert (IsPullback.of_hasPullback _ _)).paste_vert
    (IsPullback.of_hasPullback _ _)

private theorem lift_comp_iso {PO Pl W₀ T SO Sl : Scheme.{0}} {f : W₀ ⟶ T} {gO : SO ⟶ T}
    {gl : Sl ⟶ T} {v : SO ⟶ Sl} {fstO : PO ⟶ W₀} {πO : PO ⟶ SO}
    {fstl : Pl ⟶ W₀} {πl : Pl ⟶ Sl} (HO : IsPullback fstO πO f gO) (Hl : IsPullback fstl πl f gl)
    (w : PO ⟶ Pl) (h1 : w ≫ fstl = fstO) (h2 : w ≫ πl = πO ≫ v)
    (k : pullback f gO ⟶ pullback f gl) (hk1 : k ≫ pullback.fst f gl = pullback.fst f gO)
    (hk2 : k ≫ pullback.snd f gl = pullback.snd f gO ≫ v) :
    k ≫ Hl.isoPullback.inv = HO.isoPullback.inv ≫ w := by
  rw [← cancel_mono Hl.isoPullback.hom, Category.assoc, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]
  apply pullback.hom_ext
  · rw [hk1, Category.assoc, Category.assoc, Hl.isoPullback_hom_fst, h1, HO.isoPullback_inv_fst]
  · rw [hk2, Category.assoc, Category.assoc, Hl.isoPullback_hom_snd, h2,
      HO.isoPullback_inv_snd_assoc]

private theorem chain3 {A₁ A₂ B₁ B₂ C₁ C₂ D₁ D₂ : Scheme.{0}} {a₁ : A₁ ⟶ B₁} {b₁ : B₁ ⟶ C₁}
    {c₁ : C₁ ⟶ D₁} {a₂ : A₂ ⟶ B₂} {b₂ : B₂ ⟶ C₂} {c₂ : C₂ ⟶ D₂} {iA : A₁ ⟶ A₂} {iB : B₁ ⟶ B₂}
    {iC : C₁ ⟶ C₂} {iD : D₁ ⟶ D₂} (h₁ : iA ≫ a₂ = a₁ ≫ iB) (h₂ : iB ≫ b₂ = b₁ ≫ iC)
    (h₃ : iC ≫ c₂ = c₁ ≫ iD) : iA ≫ (a₂ ≫ b₂) ≫ c₂ = ((a₁ ≫ b₁) ≫ c₁) ≫ iD := by
  simp only [Category.assoc]
  rw [reassoc_of% h₁, reassoc_of% h₂, h₃]

private theorem transport (ℓ : ℕ) [Fact ℓ.Prime] {U W₀ U' : Scheme.{0}} (a : W₀ ⟶ U)
    [AlgebraicGeometry.Etale a] {x y : U' ⟶ W₀} [AlgebraicGeometry.Etale x]
    [AlgebraicGeometry.Etale y] (hxy : x = y) {C : Type*} [Category C] [HasZeroMorphisms C]
    (H : SmallEtaleAbelianSheaf U ⥤ C) (ν : ℕ) :
    (H.map (shriekGenMap ℓ a x ν) = 0 → H.map (shriekGenMap ℓ a y ν) = 0) ∧
      ∀ (L : C) (β : L ⟶ H.obj (shriekGen ℓ a ν)),
        (∃ α : H.obj (shriekGen ℓ (x ≫ a) ν) ⟶ L, α ≫ β = H.map (shriekGenMap ℓ a x ν)) →
          ∃ α : H.obj (shriekGen ℓ (y ≫ a) ν) ⟶ L, α ≫ β = H.map (shriekGenMap ℓ a y ν) := by
  subst hxy
  exact ⟨id, fun _ _ h ↦ h⟩

private theorem stage_conj (ℓ : ℕ) [Fact ℓ.Prime] {B : Type} [CommRing B] (D : ElemFibData B)
    {W : Scheme.{0}} (e : W ⟶ D.X) [IsOpenImmersion e] {W₀ : Scheme.{0}} (j₀ : W₀ ⟶ W)
    [AlgebraicGeometry.Etale j₀] {Bl BO : Type} [CommRing Bl] [CommRing BO] (φl : B →+* Bl)
    (φO : B →+* BO) (v : Spec (.of BO) ⟶ Spec (.of Bl)) {iP : bcP D φO ⟶ bcP D φl}
    {iW : bcW D e φO ⟶ bcW D e φl} {iW₀ : bcW₀ D e j₀ φO ⟶ bcW₀ D e j₀ φl}
    (hJ : IsPullback iW (bcE D e φO) (bcE D e φl) iP)
    (hP : IsPullback iP (pullback.snd D.f (Spec.map (CommRingCat.ofHom φO)))
      (pullback.snd D.f (Spec.map (CommRingCat.ofHom φl))) v)
    (hA : IsPullback iW₀ (bcJ₀ D e j₀ φO) (bcJ₀ D e j₀ φl) iW) {V U' : Scheme.{0}}
    (j : V ⟶ bcW₀ D e j₀ φl) [AlgebraicGeometry.Etale j] {x : U' ⟶ V}
    (h' : U' ⟶ bcW₀ D e j₀ φO) [AlgebraicGeometry.Etale h'] (hH : IsPullback x h' j iW₀)
    (ν q : ℕ) [IsIso (higherShriekBaseChange (bcE D e φl)
      (pullback.snd D.f (Spec.map (CommRingCat.ofHom φl))) (bcE D e φO)
      (pullback.snd D.f (Spec.map (CommRingCat.ofHom φO))) hJ hP q)] :
    ∃ (α : (bcHigher D e φO q).obj (shriekGen ℓ (h' ≫ bcJ₀ D e j₀ φO) ν) ≅
        (smallEtalePullback v).obj ((bcHigher D e φl q).obj (shriekGen ℓ (j ≫ bcJ₀ D e j₀ φl) ν)))
      (β : (smallEtalePullback v).obj ((bcHigher D e φl q).obj (shriekGen ℓ (bcJ₀ D e j₀ φl) ν)) ≅
        (bcHigher D e φO q).obj (shriekGen ℓ (bcJ₀ D e j₀ φO) ν)),
      (bcHigher D e φO q).map (shriekGenMap ℓ (bcJ₀ D e j₀ φO) h' ν) =
        α.hom ≫ (smallEtalePullback v).map
          ((bcHigher D e φl q).map (shriekGenMap ℓ (bcJ₀ D e j₀ φl) j ν)) ≫ β.hom := by
  have hF₁ : RfShriek.higher (bcE D e φl) (pullback.snd D.f (Spec.map (CommRingCat.ofHom φl))) q =
      bcHigher D e φl q := rfl
  have hF₂ : RfShriek.higher (bcE D e φO) (pullback.snd D.f (Spec.map (CommRingCat.ofHom φO))) q =
      bcHigher D e φO q := rfl
  have H := higher_shriekGenMap_baseChange ℓ (bcE D e φl)
    (pullback.snd D.f (Spec.map (CommRingCat.ofHom φl))) (bcE D e φO)
    (pullback.snd D.f (Spec.map (CommRingCat.ofHom φO))) hJ hP q (bcJ₀ D e j₀ φl)
    (bcJ₀ D e j₀ φO) j h' hA hH ν
  rw [hF₁, hF₂] at H
  exact H

private theorem null_of_conj {C : Type*} [Category C] [HasZeroMorphisms C] {A B A' B' : C}
    {X : A ⟶ B} {Y : A' ⟶ B'} (α : A' ≅ A) (β : B ≅ B') (h : Y = α.hom ≫ X ≫ β.hom)
    (hY : Y = 0) : X = 0 := by
  have := congrArg (fun m ↦ α.inv ≫ m ≫ β.inv) (h.symm.trans hY)
  simpa using this

private theorem fact_of_conj {C : Type*} [Category C] {A B A' B' L M : C}
    {X : A ⟶ B} {Y : A' ⟶ B'} (α : A' ≅ A) (β : B ≅ B') (h : Y = α.hom ≫ X ≫ β.hom)
    (eL : M ≅ L) (α' : A' ⟶ L) (β₂ : L ⟶ B') [Mono β₂] (h2 : α' ≫ β₂ = Y) :
    ∃ (a : A ⟶ M) (b : M ⟶ B), Mono b ∧ a ≫ b = X :=
  ⟨α.inv ≫ α' ≫ eL.inv, eL.hom ≫ β₂ ≫ β.inv, inferInstance, by
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, reassoc_of% h2, h]
    simp⟩

private def lamIso (ℓ : ℕ) [Fact ℓ.Prime] {Y Y' : Scheme.{0}} (v : Y' ⟶ Y) (ν : ℕ) :
    (smallEtalePullback v).obj (shriekGen ℓ (𝟙 Y) ν) ≅ shriekGen ℓ (𝟙 Y') ν :=
  (smallEtalePullback v).mapIso (shriekGenIso ℓ (𝟙 Y) ν) ≪≫
    (shriekCartesianIso (𝟙 Y) v v (𝟙 Y') (IsPullback.of_id_snd (f := v))).app _ ≪≫
    (shriek (𝟙 Y')).mapIso (constIso v _) ≪≫ (shriekGenIso ℓ (𝟙 Y') ν).symm

end RSLs1

set_option maxHeartbeats 400000 in
open RSLs1 in

/-- The relative step descends from the colimit to a stage -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {B : Type} [CommRing B]
    (D : ElemFibData B) {W : Scheme.{0}} (e : W ⟶ D.X) [IsOpenImmersion e] [IsAffine W]
    {W₀ : Scheme.{0}} (j₀ : W₀ ⟶ W) [AlgebraicGeometry.Etale j₀] [IsAffine W₀] (w₀ : W₀) (ν : ℕ)
    {I : Type} [SmallCategory I] [IsCofiltered I] (R : Iᵒᵖ ⥤ CommRingCat.{0})
    (φ : ∀ i, B →+* R.obj (Opposite.op i))
    (hφ : ∀ {i j : I} (a : i ⟶ j), (R.map a.op).hom.comp (φ j) = φ i)
    {c : Cocone R} (hc : IsColimit c) (φO : B →+* c.pt)
    (hφO : ∀ i, (c.ι.app (Opposite.op i)).hom.comp (φ i) = φO)
    (Hiso : ∀ (i : I) (q : ℕ) {U' P' : Scheme.{0}} (j' : U' ⟶ P') (p' : P' ⟶ Spec (.of c.pt))
      [IsOpenImmersion j'] [QuasiCompact p'] [QuasiSeparated p'] {i' : P' ⟶ bcP D (φ i)}
      {u' : U' ⟶ bcW D e (φ i)}
      (hJ : IsPullback u' j' (bcE D e (φ i)) i')
      (hP : IsPullback i' p' (pullback.snd D.f (Spec.map (CommRingCat.ofHom (φ i))))
        (Spec.map (CommRingCat.ofHom (c.ι.app (Opposite.op i)).hom))),
      IsIso (higherShriekBaseChange (bcE D e (φ i))
        (pullback.snd D.f (Spec.map (CommRingCat.ofHom (φ i)))) j' p' hJ hP q))
    (hSL : RelStepConclusionAt ℓ D e j₀ φO ν w₀) :
    ∃ (i : I) (U : Scheme.{0}) (j : U ⟶ bcW₀ D e j₀ (φ i)) (_ : AlgebraicGeometry.Etale j) (u : U),
      IsAffine U ∧ pullback.fst j₀ _ (j u) = w₀ ∧
      (∃ y : Spec (.of c.pt), Spec.map (CommRingCat.ofHom (c.ι.app (Opposite.op i)).hom) y =
        bcPi D e j₀ (φ i) (j u)) ∧
      (∀ q, q ≠ 2 →
        (smallEtalePullback (Spec.map (CommRingCat.ofHom (c.ι.app (Opposite.op i)).hom))).map
          ((bcHigher D e (φ i) q).map (shriekGenMap ℓ (bcJ₀ D e j₀ (φ i)) j ν)) = 0) ∧
      ∃ (α : (smallEtalePullback (Spec.map (CommRingCat.ofHom (c.ι.app (Opposite.op i)).hom))).obj
            ((bcHigher D e (φ i) 2).obj (shriekGen ℓ (j ≫ bcJ₀ D e j₀ (φ i)) ν)) ⟶
          (smallEtalePullback (Spec.map (CommRingCat.ofHom (c.ι.app (Opposite.op i)).hom))).obj
            (shriekGen ℓ (𝟙 (Spec (.of (R.obj (Opposite.op i))))) ν))
        (β : (smallEtalePullback (Spec.map (CommRingCat.ofHom (c.ι.app (Opposite.op i)).hom))).obj
            (shriekGen ℓ (𝟙 (Spec (.of (R.obj (Opposite.op i))))) ν) ⟶
          (smallEtalePullback (Spec.map (CommRingCat.ofHom (c.ι.app (Opposite.op i)).hom))).obj
            ((bcHigher D e (φ i) 2).obj (shriekGen ℓ (bcJ₀ D e j₀ (φ i)) ν))),
        Mono β ∧ α ≫ β =
          (smallEtalePullback (Spec.map (CommRingCat.ofHom (c.ι.app (Opposite.op i)).hom))).map
          ((bcHigher D e (φ i) 2).map (shriekGenMap ℓ (bcJ₀ D e j₀ (φ i)) j ν)) := by
  obtain ⟨U₂, j₂, hj₂, u₂, hU₂, hpt, hnull, α₂, β₂, hmono, hαβ₂⟩ := hSL
  have HO := isPullback_iter j₀ e D.f (Spec.map (CommRingCat.ofHom φO))
  have hL : IsLimit (Scheme.Spec.mapCone (coneRightOpOfCocone c)) :=
    isLimitOfPreserves Scheme.Spec (isLimitConeRightOpOfCocone _ hc)
  have hAff : ∀ i, IsAffine ((R.rightOp ⋙ Scheme.Spec).obj i) := fun i ↦
    inferInstanceAs (IsAffine (Spec _))
  have ht : ∀ {i j : I} (a : i ⟶ j), (R.rightOp ⋙ Scheme.Spec).map a ≫
      Spec.map (CommRingCat.ofHom (φ j)) = Spec.map (CommRingCat.ofHom (φ i)) := by
    intro i j a
    change Spec.map (R.map a.op) ≫ Spec.map (CommRingCat.ofHom (φ j)) = _
    rw [← Spec.map_comp]
    congr 1
    ext x
    exact RingHom.congr_fun (hφ a) x
  have htc : ∀ i, (Scheme.Spec.mapCone (coneRightOpOfCocone c)).π.app i ≫
      Spec.map (CommRingCat.ofHom (φ i)) = Spec.map (CommRingCat.ofHom φO) := by
    intro i
    change Spec.map (c.ι.app (Opposite.op i)) ≫ Spec.map (CommRingCat.ofHom (φ i)) = _
    rw [← Spec.map_comp]
    congr 1
    ext x
    exact RingHom.congr_fun (hφO i) x
  obtain ⟨l, V, hV, g, hg, h, hh, ⟨z, hz⟩⟩ := exists_stage_etale_nbhd (R.rightOp ⋙ Scheme.Spec)
    (fun i ↦ Spec.map (CommRingCat.ofHom (φ i))) ht hL (Spec.map (CommRingCat.ofHom φO)) htc
    ((j₀ ≫ e) ≫ D.f) (j₂ ≫ HO.isoPullback.hom) u₂
  have Hl := isPullback_iter j₀ e D.f (Spec.map (CommRingCat.ofHom (φ l)))
  have hS : Spec.map (CommRingCat.ofHom φO) =
      Spec.map (CommRingCat.ofHom (c.ι.app (Opposite.op l)).hom) ≫
        Spec.map (CommRingCat.ofHom (φ l)) := by
    rw [← hφO l, CommRingCat.ofHom_comp, Spec.map_comp]
  obtain ⟨iP, hP, hPf⟩ := exists_bc D.f (Spec.map (CommRingCat.ofHom (φ l)))
    (Spec.map (CommRingCat.ofHom (c.ι.app (Opposite.op l)).hom)) _ hS
  obtain ⟨iW, hJ, hJf⟩ := exists_bc e (pullback.fst D.f (Spec.map (CommRingCat.ofHom (φ l)))) iP _
    hPf.symm
  obtain ⟨iW₀, hA, hAf⟩ := exists_bc j₀
    (pullback.fst e (pullback.fst D.f (Spec.map (CommRingCat.ofHom (φ l))))) iW _ hJf.symm
  have h2 := chain3 hA.w hJ.w hP.w
  have Kc := lift_comp_iso HO Hl iW₀ hAf h2
    (pullback.lift (pullback.fst ((j₀ ≫ e) ≫ D.f) (Spec.map (CommRingCat.ofHom φO)))
      (pullback.snd ((j₀ ≫ e) ≫ D.f) (Spec.map (CommRingCat.ofHom φO)) ≫
        (Scheme.Spec.mapCone (coneRightOpOfCocone c)).π.app l)
      (pullback.condition.trans ((congrArg (pullback.snd _ _ ≫ ·) (htc l)).symm.trans
        (Category.assoc _ _ _).symm)))
    (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
  have hH : IsPullback (pullback.fst g (pullback.lift (pullback.fst ((j₀ ≫ e) ≫ D.f) (Spec.map (CommRingCat.ofHom φO)))
          (pullback.snd ((j₀ ≫ e) ≫ D.f) (Spec.map (CommRingCat.ofHom φO)) ≫
            (Scheme.Spec.mapCone (coneRightOpOfCocone c)).π.app l)
          (pullback.condition.trans ((congrArg (pullback.snd _ _ ≫ ·) (htc l)).symm.trans
            (Category.assoc _ _ _).symm))))
      (pullback.snd g (pullback.lift (pullback.fst ((j₀ ≫ e) ≫ D.f) (Spec.map (CommRingCat.ofHom φO)))
          (pullback.snd ((j₀ ≫ e) ≫ D.f) (Spec.map (CommRingCat.ofHom φO)) ≫
            (Scheme.Spec.mapCone (coneRightOpOfCocone c)).π.app l)
          (pullback.condition.trans ((congrArg (pullback.snd _ _ ≫ ·) (htc l)).symm.trans
            (Category.assoc _ _ _).symm))) ≫ HO.isoPullback.inv)
      (g ≫ Hl.isoPullback.inv) iW₀ :=
    (IsPullback.of_hasPullback g _).of_iso (Iso.refl _) (Iso.refl _) HO.isoPullback.symm
      Hl.isoPullback.symm (by simp) (by simp) (by simp) Kc
  have e2 : h ≫ j₂ = pullback.snd g _ ≫ HO.isoPullback.inv :=
    (by simp : h ≫ j₂ = (h ≫ j₂ ≫ HO.isoPullback.hom) ≫ HO.isoPullback.inv).trans
      (congrArg (· ≫ HO.isoPullback.inv) hh)
  have hEh : AlgebraicGeometry.Etale (h ≫ j₂) := by rw [e2]; infer_instance
  have hEh' : AlgebraicGeometry.Etale h := AlgebraicGeometry.Etale.of_comp (f := h) j₂
  have e3 : pullback.fst g _ ≫ (g ≫ Hl.isoPullback.inv) = (h ≫ j₂) ≫ iW₀ := by
    rw [e2]; exact hH.w
  refine ⟨l, V, g ≫ Hl.isoPullback.inv, inferInstance, pullback.fst g _ z, hV, ?_,
    ⟨bcPi D e j₀ φO (j₂ u₂), ?_⟩, fun q hq ↦ ?_, ?_⟩
  · have e4 : (pullback.fst g _ ≫ (g ≫ Hl.isoPullback.inv)) ≫ pullback.fst j₀ _ =
        (h ≫ j₂) ≫ pullback.fst j₀ _ :=
      (congrArg (· ≫ pullback.fst j₀ _) e3).trans
        ((Category.assoc _ _ _).trans (congrArg ((h ≫ j₂) ≫ ·) hAf))
    have e5 := congrArg (fun m ↦ m z) e4
    simp only [Scheme.Hom.comp_apply] at e5 ⊢
    rw [hz] at e5
    exact e5.trans hpt
  · have e4 : (pullback.fst g _ ≫ (g ≫ Hl.isoPullback.inv)) ≫
        ((bcJ₀ D e j₀ (φ l) ≫ bcE D e (φ l)) ≫ pullback.snd D.f _) =
        (h ≫ j₂) ≫ (((bcJ₀ D e j₀ φO ≫ bcE D e φO) ≫ pullback.snd D.f _) ≫
          Spec.map (CommRingCat.ofHom (c.ι.app (Opposite.op l)).hom)) :=
      (congrArg (· ≫ ((bcJ₀ D e j₀ (φ l) ≫ bcE D e (φ l)) ≫ pullback.snd D.f _)) e3).trans
        ((Category.assoc _ _ _).trans (congrArg ((h ≫ j₂) ≫ ·) h2))
    have e5 := congrArg (fun m ↦ m z) e4
    simp only [Scheme.Hom.comp_apply, bcPi] at e5 ⊢
    rw [hz] at e5
    exact e5.symm
  · have := Hiso l q (bcE D e φO) (pullback.snd D.f (Spec.map (CommRingCat.ofHom φO))) hJ hP
    obtain ⟨α, β, hαβ⟩ := stage_conj ℓ D e j₀ (φ l) φO _ hJ hP hA (g ≫ Hl.isoPullback.inv)
      (pullback.snd g _ ≫ HO.isoPullback.inv) hH ν q
    exact null_of_conj α β hαβ ((transport ℓ (bcJ₀ D e j₀ φO) e2 (bcHigher D e φO q) ν).1
      ((refine_shriekGenMap ℓ (bcJ₀ D e j₀ φO) j₂ h (bcHigher D e φO q) ν).1 (hnull q hq)))
  · have := Hiso l 2 (bcE D e φO) (pullback.snd D.f (Spec.map (CommRingCat.ofHom φO))) hJ hP
    obtain ⟨α, β, hαβ⟩ := stage_conj ℓ D e j₀ (φ l) φO _ hJ hP hA (g ≫ Hl.isoPullback.inv)
      (pullback.snd g _ ≫ HO.isoPullback.inv) hH ν 2
    obtain ⟨α', hα'⟩ := (transport ℓ (bcJ₀ D e j₀ φO) e2 (bcHigher D e φO 2) ν).2 _ β₂
      ((refine_shriekGenMap ℓ (bcJ₀ D e j₀ φO) j₂ h (bcHigher D e φO 2) ν).2 _ α₂ β₂ hαβ₂)
    exact fact_of_conj α β hαβ
      (lamIso ℓ (Spec.map (CommRingCat.ofHom (c.ι.app (Opposite.op l)).hom)) ν) α' β₂ hα'

end WeilConjectures.Etale
end

end
