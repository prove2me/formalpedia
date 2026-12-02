-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intake100.P16.transformationUnitAndInverse
-- status  : ACCEPTED   (prove)
-- author  : @sattath
-- created : 2026-12-02T15:15:14.380893+00:00
-- url     : https://prove2.me/submissions/1798cc66-a0c7-41b1-bb40-561a1d4fb70c

-- Proved automatically by prove2me-at-weekly-reset (https://github.com/sattath/prove2me-at-weekly-reset), an unattended Claude Code agent.
import Definitions.hex_ad.hex_fb.Def_QAlgorithms_Papers_Independent_Intake100_P16

open CategoryTheory CategoryTheory.Bicategory
open QAlgorithms.Papers.Independent.Intake100.P16

universe w v u uS vS wS uT vT wT uC vC

section
variable {B : Type uT} [Bicategory.{wT, vT} B]

lemma p16_whiskerLeft_conj {a b : B} {f : a ⟶ a} (u : f ≅ 𝟙 a) {x y : a ⟶ b} (φ : x ⟶ y) :
    f ◁ φ = u.hom ▷ x ≫ (λ_ x).hom ≫ φ ≫ (λ_ y).inv ≫ u.inv ▷ y := by
  calc f ◁ φ = f ◁ φ ≫ u.hom ▷ y ≫ u.inv ▷ y := by simp
    _ = u.hom ▷ x ≫ 𝟙 a ◁ φ ≫ u.inv ▷ y := by rw [whisker_exchange_assoc]
    _ = _ := by simp

lemma p16_whiskerRight_conj {a b : B} {g : b ⟶ b} (u : g ≅ 𝟙 b) {x y : a ⟶ b} (φ : x ⟶ y) :
    φ ▷ g = x ◁ u.hom ≫ (ρ_ x).hom ≫ φ ≫ (ρ_ y).inv ≫ y ◁ u.inv := by
  calc φ ▷ g = φ ▷ g ≫ y ◁ u.hom ≫ y ◁ u.inv := by simp
    _ = x ◁ u.hom ≫ φ ▷ 𝟙 b ≫ y ◁ u.inv := by rw [← whisker_exchange_assoc]
    _ = _ := by simp

lemma p16_pre {a b : B} {f : a ⟶ a} (u : f ≅ 𝟙 a) (x : a ⟶ b) :
    ((λ_ f).inv ≫ u.inv ▷ f) ▷ x ≫ (α_ _ _ _).hom ≫ u.hom ▷ (f ≫ x) ≫ (λ_ (f ≫ x)).hom = 𝟙 _ := by
  rw [whiskerRight_comp]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← comp_whiskerRight_assoc, Category.assoc, ← comp_whiskerRight u.inv,
    Iso.inv_hom_id, id_whiskerRight, Category.comp_id]
  bicategory

lemma p16_whiskerRight_inj {a b : B} {g : b ⟶ b} (u : g ≅ 𝟙 b) {x y : a ⟶ b} (φ ψ : x ⟶ y)
    (h : φ ▷ g = ψ ▷ g) : φ = ψ := by
  rw [p16_whiskerRight_conj u φ, p16_whiskerRight_conj u ψ] at h
  have := congrArg (fun t => (ρ_ x).inv ≫ x ◁ u.inv ≫ t ≫ y ◁ u.hom ≫ (ρ_ y).hom) h
  simpa using this
end

theorem p16_part1
    {S : Type uS} [Bicategory.{wS, vS} S]
    {T : Type uT} [Bicategory.{wT, vT} T]
    (F G : Pseudofunctor S T) (r : UnitFreeStrongTrans F G) (X : S) :
      (r.naturality (𝟙 X)).hom ≫ r.app X ◁ (G.mapId X).hom =
        (F.mapId X).hom ▷ r.app X ≫ (Bicategory.leftUnitor (r.app X)).hom ≫
          (Bicategory.rightUnitor (r.app X)).inv := by
  set N := (r.naturality (𝟙 X)).hom with hN
  have h2 := r.naturality_naturality (λ_ (𝟙 X)).hom
  have h1 := r.naturality_comp (𝟙 X) (𝟙 X)
  rw [F.mapComp_id_left_hom, G.mapComp_id_left_hom] at h1
  have h11 : (r.naturality (𝟙 X ≫ 𝟙 X)).hom =
      F.map₂ (λ_ (𝟙 X)).hom ▷ r.app X ≫ N ≫ r.app X ◁ G.map₂ (λ_ (𝟙 X)).inv := by
    rw [reassoc_of% h2, ← whiskerLeft_comp, ← G.map₂_comp, Iso.hom_inv_id, G.map₂_id,
      whiskerLeft_id, Category.comp_id]
  rw [h11] at h1
  -- E
  have hE : N ≫ r.app X ◁ ((λ_ (G.map (𝟙 X))).inv ≫ (G.mapId X).inv ▷ G.map (𝟙 X)) =
      ((λ_ (F.map (𝟙 X))).inv ≫ (F.mapId X).inv ▷ F.map (𝟙 X)) ▷ r.app X ≫
        (α_ _ _ _).hom ≫ F.map (𝟙 X) ◁ N ≫ (α_ _ _ _).inv ≫ N ▷ G.map (𝟙 X) ≫
        (α_ _ _ _).hom := by
    have := h1
    simp only [Category.assoc, comp_whiskerRight, whiskerLeft_comp] at this ⊢
    rw [← whiskerLeft_comp_assoc, ← G.map₂_comp, Iso.inv_hom_id, G.map₂_id,
      whiskerLeft_id, Category.id_comp] at this
    exact (cancel_epi _).1 this
  rw [p16_whiskerLeft_conj (F.mapId X) N] at hE
  have hpre := p16_pre (F.mapId X) (r.app X)
  simp only [Category.assoc] at hE hpre
  rw [reassoc_of% hpre] at hE
  have hQ := (cancel_epi N).1 hE
  have hNG : N ▷ G.map (𝟙 X) = (α_ _ _ _).hom ≫ (F.mapId X).hom ▷ (r.app X ≫ G.map (𝟙 X)) ≫
      (λ_ _).hom ≫ r.app X ◁ ((λ_ (G.map (𝟙 X))).inv ≫ (G.mapId X).inv ▷ G.map (𝟙 X)) ≫
      (α_ _ _ _).inv := by
    rw [hQ]; simp
  have hNT : N = (F.mapId X).hom ▷ r.app X ≫ (λ_ (r.app X)).hom ≫ (ρ_ (r.app X)).inv ≫
      r.app X ◁ (G.mapId X).inv := by
    apply p16_whiskerRight_inj (G.mapId X)
    rw [hNG]
    bicategory
  rw [hNT]; simp

lemma p16_heq_id_eq {C : Type u} [Category.{v} C] {X Y : C} (m : X ⟶ Y) (hXY : X = Y)
    (hm : HEq m (𝟙 X)) : m = eqToHom hXY := by
  subst hXY; simpa using eq_of_heq hm

lemma p16_conj {C : Type u} [Category.{v} C] {A Bq Rr Ss V : C} (M : A ⟶ Bq) (K : Rr ≅ Ss)
    (p : Bq = Rr) (q : Ss = V) (s : A = V)
    (h : M ≫ eqToHom p ≫ K.hom ≫ eqToHom q = eqToHom s) : HEq M K.inv := by
  subst p q s
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h
  rw [(Iso.comp_hom_eq_id K).1 h]

section
variable {B : Type u} [Bicategory.{w, v} B]

lemma p16_unit_aux [Bicategory.Strict B] {x y : B} (r : x ⟶ y) (F1 : x ⟶ x) (G1 : y ⟶ y)
    (hF : F1 = 𝟙 x) (hG : G1 = 𝟙 y) (uF : F1 ⟶ 𝟙 x) (uG : G1 ⟶ 𝟙 y)
    (huF : HEq uF (𝟙 (𝟙 x))) (huG : HEq uG (𝟙 (𝟙 y))) (N : F1 ≫ r ⟶ r ≫ G1)
    (h : N ≫ r ◁ uG = uF ▷ r ≫ (λ_ r).hom ≫ (ρ_ r).inv) :
    HEq N (𝟙 (F1 ≫ r)) ∧ HEq N (𝟙 (r ≫ G1)) := by
  subst hF hG
  obtain rfl := eq_of_heq huF
  obtain rfl := eq_of_heq huG
  simp only [whiskerLeft_id, Category.comp_id, id_whiskerRight, Category.id_comp] at h
  subst h
  rw [Bicategory.Strict.leftUnitor_eqToIso, Bicategory.Strict.rightUnitor_eqToIso]
  simp only [eqToIso.hom, eqToIso.inv, eqToHom_trans]
  exact ⟨eqToHom_heq_id_dom _ _ _, eqToHom_heq_id_cod _ _ _⟩

lemma p16_inv_aux [Bicategory.Strict B] {a b c d : B}
    (rX : a ⟶ c) (rY : b ⟶ d) (Ff : a ⟶ b) (Fg : b ⟶ a) (Gf : c ⟶ d) (Gg : d ⟶ c)
    (Fk : a ⟶ a) (Gk : c ⟶ c) (hFk : Fk = 𝟙 a) (hGk : Gk = 𝟙 c)
    (hF : Ff ≫ Fg = 𝟙 a) (hG : Gf ≫ Gg = 𝟙 c)
    (mF : Fk ⟶ Ff ≫ Fg) (mG : Gk ⟶ Gf ≫ Gg) (hmF : HEq mF (𝟙 (𝟙 a))) (hmG : HEq mG (𝟙 (𝟙 c)))
    (Nk : Fk ≫ rX ⟶ rX ≫ Gk) (hNk : HEq Nk (𝟙 (Fk ≫ rX)))
    (Ng : Fg ≫ rX ⟶ rY ≫ Gg) (Nf : Ff ≫ rY ≅ rX ≫ Gf)
    (h : Nk ≫ rX ◁ mG = mF ▷ rX ≫ (α_ _ _ _).hom ≫ Ff ◁ Ng ≫ (α_ _ _ _).inv ≫
      Nf.hom ▷ Gg ≫ (α_ _ _ _).hom) :
    HEq (Ff ◁ Ng) (Nf.inv ▷ Gg) := by
  subst hFk hGk
  have e1 : 𝟙 a ≫ rX = rX ≫ 𝟙 c := by
    rw [Bicategory.Strict.id_comp, Bicategory.Strict.comp_id]
  rw [p16_heq_id_eq Nk e1 hNk, p16_heq_id_eq mF hF.symm (by simpa using hmF),
    p16_heq_id_eq mG hG.symm (by simpa using hmG)] at h
  simp only [Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
    whiskerLeft_eqToHom, eqToHom_whiskerRight, eqToHom_trans] at h
  have h' := h.symm
  rw [eqToHom_comp_iff, eqToHom_comp_iff] at h'
  simp only [eqToHom_trans] at h'
  exact p16_conj _ (whiskerRightIso Nf Gg) _ _ _ h'

end

open CategoryTheory.MonoidalCategory
open scoped CategoryTheory.Pseudofunctor.StrongTrans

theorem solution
    {S : Type uS} [Bicategory.{wS, vS} S]
    {T : Type uT} [Bicategory.{wT, vT} T]
    (F G : Pseudofunctor S T) (r : UnitFreeStrongTrans F G) :
    (∀ X : S,
      (r.naturality (𝟙 X)).hom ≫ r.app X ◁ (G.mapId X).hom =
        (F.mapId X).hom ▷ r.app X ≫ (Bicategory.leftUnitor (r.app X)).hom ≫
          (Bicategory.rightUnitor (r.app X)).inv) ∧
    (Bicategory.Strict S → Bicategory.Strict T →
      IsNormalized F → IsNormalized G →
      (∀ X : S,
        HEq (r.naturality (𝟙 X)).hom (𝟙 (F.map (𝟙 X) ≫ r.app X)) ∧
        HEq (r.naturality (𝟙 X)).hom (𝟙 (r.app X ≫ G.map (𝟙 X)))) ∧
      (∀ {X Y : S} (f : X ⟶ Y) (g : Y ⟶ X), f ≫ g = 𝟙 X →
        HEq (F.map f ◁ (r.naturality g).hom)
          ((r.naturality f).inv ▷ G.map g))) := by
  refine ⟨fun X => p16_part1 F G r X, ?_⟩
  intro _ hT hF hG
  have := hT
  have hunit : ∀ X : S,
      HEq (r.naturality (𝟙 X)).hom (𝟙 (F.map (𝟙 X) ≫ r.app X)) ∧
      HEq (r.naturality (𝟙 X)).hom (𝟙 (r.app X ≫ G.map (𝟙 X))) := fun X =>
    p16_unit_aux (r.app X) (F.map (𝟙 X)) (G.map (𝟙 X)) (hF.1 X) (hG.1 X)
      (F.mapId X).hom (G.mapId X).hom (hF.2.1 X) (hG.2.1 X) _ (p16_part1 F G r X)
  refine ⟨hunit, ?_⟩
  intro X Y f g hfg
  have hk : ∀ k : X ⟶ X, k = 𝟙 X →
      HEq (r.naturality k).hom (𝟙 (F.map k ≫ r.app X)) := by
    intro k hk
    subst hk
    exact (hunit X).1
  exact p16_inv_aux (r.app X) (r.app Y) (F.map f) (F.map g) (G.map f) (G.map g)
    (F.map (f ≫ g)) (G.map (f ≫ g)) (by rw [hfg]; exact hF.1 X) (by rw [hfg]; exact hG.1 X)
    (hF.2.2 f g hfg).1 (hG.2.2 f g hfg).1 (F.mapComp f g).hom (G.mapComp f g).hom
    (hF.2.2 f g hfg).2 (hG.2.2 f g hfg).2 _ (hk _ hfg) (r.naturality g).hom (r.naturality f)
    (r.naturality_comp f g)
