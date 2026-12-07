-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.normalizedRelativePull_augmentation
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T07:22:28.888164+00:00
-- url     : https://prove2.me/submissions/064ab6c2-77bd-4905-ab9f-700f504f1e35

import Mathlib
import Definitions.hex_32.hex_11.Def_WeilConjectures_PoincareDuality_TraceFKRefinementRelativeAugmentation
import Theorems.hex_0e.hex_be.Thm_WeilConjectures_Etale_TraceFlat_shriekCartesian_counit
import Theorems.hex_6b.hex_ff.Thm_WeilConjectures_PoincareDuality_TraceFK_chartForgetSupport_const

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.normalizedRelativePull_augmentation`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

open private WeilConjectures.PoincareDuality.TraceFK.refinementTargetRestriction WeilConjectures.PoincareDuality.TraceFK.supportRestriction from Definitions.hex_08.hex_ca.Def_WeilConjectures_PoincareDuality_TraceFKRefinementRelativeCoefficient

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat
open WeilConjectures.CurveTrace.ParallelComponents.Pasting (shriekCartesianIso)

namespace WeilConjectures.PoincareDuality.TraceFK
open private refinementTargetRestriction supportRestriction from Definitions.hex_08.hex_ca.Def_WeilConjectures_PoincareDuality_TraceFKRefinementRelativeCoefficient

local notation "PB" => smallEtalePullback

variable {U P Q Y : Scheme.{0}} (j : U ⟶ P) (j' : U ⟶ Q)
    [IsOpenImmersion j] [IsOpenImmersion j'] {r : P ⟶ Q}
    (h : IsPullback (𝟙 U) j j' r) (p : Q ⟶ Y) (F : SmallEtaleAbelianSheaf Y)

private theorem forgetSupport_eq_counit {W : Scheme.{0}} (i : U ⟶ W) [IsOpenImmersion i]
    (f : W ⟶ Y) :
    (forgetSupport i f).app F =
      (shriek i).map (supportRestriction F i f).hom ≫
        (shriekAdj i).counit.app ((PB f).obj F) := by
  simp only [forgetSupport, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
    Functor.isoWhiskerLeft_hom, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Iso.trans_hom, Iso.symm_hom, Functor.associator_hom_app, Functor.rightUnitor_hom_app,
    Category.id_comp, supportRestriction]
  rfl

private theorem paste_counit {C D E : Type*} [Category* C] [Category* D] [Category* E]
    (I : C ⥤ D) (J : E ⥤ D)
    {V W Z : C} {A B B' T : E}
    (u : V ⟶ W) (ε : W ⟶ Z)
    (k : I.obj V ⟶ J.obj A) (k' : I.obj W ⟶ J.obj B)
    (v : A ⟶ B) (w : B ⟶ T) (a : B' ≅ T) (c : J.obj T ⟶ I.obj Z)
    (h₀ : I.map u ≫ k' = k ≫ J.map v) (h₁ : k' ≫ J.map w ≫ c = I.map ε) :
    (k ≫ J.map (v ≫ w ≫ a.inv)) ≫ J.map a.hom ≫ c = I.map (u ≫ ε) := by
  rw [Category.assoc, ← J.map_comp_assoc]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, J.map_comp]
  rw [← reassoc_of% h₀, h₁, I.map_comp]

set_option backward.isDefEq.respectTransparency.types false in
private theorem refinementTarget_forget :
    (forgetSupport j (r ≫ p)).app F ≫ (smallEtalePullbackComp r p).hom.app F =
      (shriek j).map (refinementTargetRestriction j p F).hom ≫
        (shriekAdj j).counit.app ((PB r).obj ((PB p).obj F)) := by
  let J := shriek j
  let a := (supportRestriction F j (r ≫ p)).hom
  let β := (smallEtalePullbackComp r p).hom.app F
  have hn := (shriekAdj j).counit.naturality β
  change J.map ((restr j).map β) ≫ _ = _ ≫ β at hn
  rw [forgetSupport_eq_counit, Category.assoc, ← hn, ← J.map_comp_assoc]
  rfl

set_option backward.isDefEq.respectTransparency.types false in

theorem refinementRelativePullMap_forget :
    refinementRelativePullMap j j' h p F ≫ (forgetSupport j (r ≫ p)).app F ≫
      (smallEtalePullbackComp r p).hom.app F =
    (PB r).map ((forgetSupport j' p).app F) := by
  rw [refinementTarget_forget, forgetSupport_eq_counit]
  let B := (PB p).obj F
  let k := (shriekCartesianIso j' r (𝟙 U) j h).hom
  let a := (supportRestriction F j' p).hom
  let c := (restrCartesianMate j' r (𝟙 U) j h).app B
  let d := refinementTargetRestriction j (r := r) p F
  exact paste_counit (PB r) (shriek j) ((shriek j').map a)
    ((shriekAdj j').counit.app B) (k.app _) (k.app _) ((PB (𝟙 U)).map a) c d
    ((shriekAdj j).counit.app ((PB r).obj B)) (k.naturality a)
    (shriekCartesian_counit j' r (𝟙 U) j h B)

end WeilConjectures.PoincareDuality.TraceFK
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat

namespace WeilConjectures.PoincareDuality.TraceFK

local notation "PB" => smallEtalePullback

private theorem normalize_augmentation {C D : Type*} [Category* C] [Category* D]
    (L : C ⥤ D) {A B T W : C} {A' B' T' W' : D}
    (a : A ⟶ B) (e : L.obj B ⟶ B') (b : B' ⟶ A') (t : A' ⟶ T')
    (ρ : B ⟶ T) (ρ' : B' ⟶ W') (β : W' ⟶ L.obj T)
    (c : T ⟶ W) (c' : W' ⟶ T') (r : L.obj W ⟶ T') (s : A ⟶ W)
    (h₀ : e ≫ ρ' ≫ β = L.map ρ) (h₁ : β ≫ L.map c ≫ r = c')
    (h₂ : ρ' ≫ c' = b ≫ t) (h₃ : a ≫ ρ ≫ c = s) :
    (L.map a ≫ e ≫ b) ≫ t = L.map s ≫ r := by
  simp only [Category.assoc]
  rw [← h₂, ← h₁, reassoc_of% h₀]
  simp only [← L.map_comp_assoc, h₃]

set_option backward.isDefEq.respectTransparency.types false in

/-- The relative pullback and augmentations -/
theorem _root_.solution {U P Q Y : Scheme.{0}} (j : U ⟶ P)
    (j' : U ⟶ Q) [IsOpenImmersion j] [IsOpenImmersion j'] {r : P ⟶ Q}
    (h : IsPullback (𝟙 U) j j' r) (p : Q ⟶ Y) (A : Ab.{1}) :
    normalizedRelativePull j j' h p A ≫ constSupportAug j A =
      (PB r).map (constSupportAug j' A) ≫ (constIso r A).hom := by
  let L := PB r
  let F := const Y A
  let a := (shriek j').map (constIso (j' ≫ p) A).inv
  let e := refinementRelativePullMap j j' h p F
  let b := (shriek j).map (constIso (j ≫ (r ≫ p)) A).hom
  let ρ := (forgetSupport j' p).app F
  let ρ' := (forgetSupport j (r ≫ p)).app F
  let β := (smallEtalePullbackComp r p).hom.app F
  let c := (constIso p A).hom
  let c' := (constIso (r ≫ p) A).hom
  let t := constSupportAug j A
  let s := constSupportAug j' A
  let d := (constIso r A).hom
  have h₀ : e ≫ ρ' ≫ β = L.map ρ := refinementRelativePullMap_forget j j' h p F
  have h₁ : β ≫ L.map c ≫ d = c' := by
    rw [← constIso_comp_hom p r A, Iso.hom_inv_id_app_assoc]
  have h₂ : ρ' ≫ c' = b ≫ t := by
    let a₁ := (shriek j).mapIso (constIso (j ≫ (r ≫ p)) A)
    have hh : a₁.inv ≫ ρ' ≫ c' = t := chartForgetSupport_const j (r ≫ p) A
    exact ((congrArg (a₁.hom ≫ ·) hh).symm.trans (a₁.hom_inv_id_assoc (ρ' ≫ c'))).symm
  have h₃ : a ≫ ρ ≫ c = s := chartForgetSupport_const j' p A
  exact normalize_augmentation L a e b t ρ ρ' β c c' d s h₀ h₁ h₂ h₃

end WeilConjectures.PoincareDuality.TraceFK
end

end
