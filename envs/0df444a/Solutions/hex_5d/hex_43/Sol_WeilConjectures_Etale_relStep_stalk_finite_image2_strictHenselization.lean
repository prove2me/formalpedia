-- Prove2me | solution 1 for WeilConjectures.Etale.relStep_stalk_finite_image2_strictHenselization
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T03:07:06.937067+00:00
-- url     : https://prove2.me/submissions/74a6d346-970f-4e36-90b6-4aa96a6758d9

import Mathlib
import Definitions.hex_d6.hex_14.Def_WeilConjectures_PoincareDuality_AcycLocalMain
import Theorems.hex_f0.hex_83.Thm_WeilConjectures_Etale_LocConstU_H0Equiv_pullbackH
import Theorems.hex_27.hex_6b.Thm_WeilConjectures_Etale_exists_affine_stage_refinement_bcW0
import Theorems.hex_ff.hex_68.Thm_WeilConjectures_Etale_fib_iso_nested
import Theorems.hex_b8.hex_f0.Thm_WeilConjectures_Etale_isPullback_iterated
import Theorems.hex_8c.hex_ed.Thm_WeilConjectures_Etale_relStep_exists_neighbourhood_constant_h0
import Theorems.hex_7b.hex_67.Thm_WeilConjectures_Etale_relStep_finite_degree2_image_at_stage
import Theorems.hex_63.hex_cb.Thm_WeilConjectures_Etale_relStep_finite_image2_bound_refinement
import Theorems.hex_e9.hex_e4.Thm_WeilConjectures_Etale_relStep_finite_image2_of_stage_strictHenselization

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.relStep_stalk_finite_image2_strictHenselization`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality.AcycLocal

open WeilConjectures.Etale

attribute [local instance] WeilConjectures.PoincareDuality.AcycLocal.finite_Lam

section KeyLemma

variable (ℓ : ℕ) [Fact ℓ.Prime] (ν : ℕ) {A : Type} [CommRing A]
  [HenselianLocalRing A] [IsSepClosed (IsLocalRing.ResidueField A)] [IsNoetherianRing A]
  (hA : HasFiniteTypeModel A) (hℓ : IsUnit (ℓ : A))
  {K : Type} [Field K] [IsSepClosed K] (t : Spec (.of K) ⟶ Spec (.of A))
  {Ω : Type} [Field Ω] [IsSepClosed Ω] (a : Spec (.of Ω) ⟶ Spec (.of (Polynomial A)))
  (ha₁ : IsClosed ({a default} : Set (Spec (.of (Polynomial A)))))
  (ha₂ : (a ≫ piA1 A) default = IsLocalRing.closedPoint A)
  (hK : IsAlgOver (baseK t).hom)

include hA hℓ ha₁ ha₂ hK

end KeyLemma

section Assembly

variable {A : Type}
  [CommRing A]
  {K : Type}
  [Field K]
  (t : Spec (.of K) ⟶ Spec (.of A))
  {X : Scheme.{0}}
  (c : X ⟶ Spec (.of (Polynomial A)))
  [AlgebraicGeometry.Etale c]
  {Ω : Type}
  [Field Ω]
  (a : Spec (.of Ω) ⟶ X)

variable (f : X ⟶ Spec (.of A))

lemma fibMapComp_fac {U U'' : Scheme.{0}} (h' : U'' ⟶ U) (u : U ⟶ X) :
    fibMapComp t f h' u ≫ fibMap t f u = fibMap t f (h' ≫ u) := by
  apply pullback.hom_ext
  · simp only [fibMapComp, fibMap, pullback.map, Category.assoc]
    erw [pullback.lift_fst, pullback.lift_fst_assoc, pullback.lift_fst]
    simp
  · simp only [fibMapComp, fibMap, pullback.map, Category.assoc]
    erw [pullback.lift_snd, pullback.lift_snd, pullback.lift_snd]

lemma fibMapComp_snd {U U'' : Scheme.{0}} (h' : U'' ⟶ U) (u : U ⟶ X) :
    fibMapComp t f h' u ≫ pullback.snd (u ≫ f) t = pullback.snd ((h' ≫ u) ≫ f) t := by
  simp only [fibMapComp, pullback.map]
  erw [pullback.lift_snd]
  simp

end Assembly

section E2

variable (ℓ : ℕ) [Fact ℓ.Prime] (ν : ℕ) {A : Type} [CommRing A]
  [HenselianLocalRing A] [IsSepClosed (IsLocalRing.ResidueField A)] [IsNoetherianRing A]
  (hA : HasFiniteTypeModel A) (hℓ : IsUnit (ℓ : A))
  {K : Type} [Field K] [IsSepClosed K] (t : Spec (.of K) ⟶ Spec (.of A))
  {X : Scheme.{0}} (c : X ⟶ Spec (.of (Polynomial A))) [AlgebraicGeometry.Etale c]
  [QuasiCompact c] [QuasiSeparated c]
  {Ω : Type} [Field Ω] [IsSepClosed Ω] (a : Spec (.of Ω) ⟶ X)
  (ha₁ : IsClosed ({(a ≫ c) default} : Set (Spec (.of (Polynomial A)))))
  (ha₂ : (a ≫ c ≫ piA1 A) default = IsLocalRing.closedPoint A)
  (hK : IsAlgOver (baseK t).hom)

include hA hℓ ha₁ ha₂ hK

end E2

end WeilConjectures.PoincareDuality.AcycLocal
end

end

section

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale WeilConjectures.Etale.ShStalk
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.AcycLocal WeilConjectures.PoincareDuality.FundSucc
open WeilConjectures.P1Proper.ElemFib

namespace WeilConjectures.Etale

private theorem h0_pullback_to_field_eq {Ω : Type} [Field Ω] {U : Scheme.{0}}
    (p p' : U ⟶ Spec (.of Ω)) (A : Ab.{1}) (y : (const (Spec (.of Ω)) A).H 0) :
    pullbackH p A 0 y = pullbackH p' A 0 y := by
  apply (LocConstU.H0Equiv U A).injective
  rw [LocConstU.H0Equiv_pullbackH, LocConstU.H0Equiv_pullbackH]
  ext x
  exact congrArg _ (Subsingleton.elim (p x) (p' x))

private theorem constant_h0_of_iso_square {Ω : Type} [Field Ω] {F F' U U' : Scheme.{0}}
    (m : U ⟶ F) (m' : U' ⟶ F') (p : U ⟶ Spec (.of Ω)) (p' : U' ⟶ Spec (.of Ω))
    (e : F ≅ F') (d : U ≅ U') (h : d.hom ≫ m' = m ≫ e.hom) (A : Ab.{1})
    (H : ∀ z : (const F A).H 0, ∃ c : (const (Spec (.of Ω)) A).H 0,
      pullbackH m A 0 z = pullbackH p A 0 c) :
    ∀ z : (const F' A).H 0, ∃ c : (const (Spec (.of Ω)) A).H 0,
      pullbackH m' A 0 z = pullbackH p' A 0 c := by
  intro z
  obtain ⟨c, hc⟩ := H (pullbackH e.hom A 0 z)
  refine ⟨c, ?_⟩
  have hinj : Function.Injective (pullbackH d.hom A 0) :=
    (show Function.LeftInverse (pullbackH d.inv A 0) (pullbackH d.hom A 0) from
      fun y => by rw [← pullbackH_comp, d.inv_hom_id, pullbackH_id]).injective
  apply hinj
  rw [← pullbackH_comp, h, pullbackH_comp, hc, ← pullbackH_comp]
  exact h0_pullback_to_field_eq p (d.hom ≫ p') A c

private theorem constant_h0_of_iso_square_fin (ℓ : ℕ) [Fact ℓ.Prime] (ν : ℕ) {Ω : Type} [Field Ω]
    {F F' U U' : Scheme.{0}} (m : U ⟶ F) (m' : U' ⟶ F') (p : U ⟶ Spec (.of Ω)) (p' : U' ⟶ Spec (.of Ω))
    (e : F ≅ F') (d : U ≅ U') (h : d.hom ≫ m' = m ≫ e.hom)
    (H : ∀ z : (const F (Lam.{0} ℓ ν)).H 0, ∃ c : (const (Spec (.of Ω)) (Lam.{0} ℓ ν)).H 0,
      pullbackH m (Lam.{0} ℓ ν) 0 z = pullbackH p (Lam.{0} ℓ ν) 0 c) :
    ∀ z : Hfin ℓ F' ν 0, ∃ c : Hfin ℓ (Spec (.of Ω)) ν 0,
      pullbackFin ℓ m' ν 0 z = pullbackFin ℓ p' ν 0 c :=
  constant_h0_of_iso_square m m' p p' e d h (Lam.{0} ℓ ν) H

set_option maxHeartbeats 1000000 in

/-- Bound on degree-two stalk images over the strict henselization, stable under refinement -/
theorem _root_.solution
    (ℓ : ℕ) [Fact ℓ.Prime] (K : Type) [Field K] [PerfectField K] {B : Type} [CommRing B]
    [Algebra K B] [Algebra.FiniteType K B] (hℓ : IsUnit (ℓ : B))
    (D : ElemFibData B) {W : Scheme.{0}} (e : W ⟶ D.X) [IsOpenImmersion e] [IsAffine W]
    (u : W ⟶ Spec (.of (Polynomial B)))
    [Etale u] (hu : e ≫ D.f = u ≫ piA1 B) {W₀ : Scheme.{0}} (j₀ : W₀ ⟶ W)
    [Etale j₀] [IsAffine W₀] (w₀ : W₀) (hw₀ : IsClosed ({w₀} : Set W₀))
    {Ω₀ : Type} [Field Ω₀] [IsSepClosed Ω₀] (s : Spec (.of Ω₀) ⟶ Spec (.of B))
    (hws : (j₀ ≫ e ≫ D.f) w₀ = s default)
    (ν : ℕ) (x : Spec (OSh s)) :
    let φ := algebraMap B (OSh s)
    ∃ (U : Scheme.{0}) (j : U ⟶ bcW₀ D e j₀ φ) (_ : Etale j) (y : U),
      IsAffine U ∧ pullback.fst j₀ _ (j y) = w₀ ∧
      let m := (Scheme.pointSmallEtale (algPt _ x)).sheafFiber.map
        ((bcHigher D e φ 2).map (shriekGenMap ℓ (bcJ₀ D e j₀ φ) j ν))
      (Finite (Set.range m) ∧ Nat.card (Set.range m) ≤ ℓ ^ (ν + 1)) ∧
      ∀ {Z : Scheme.{0}} (k : Z ⟶ U) [Etale k],
        let m' := (Scheme.pointSmallEtale (algPt _ x)).sheafFiber.map
          ((bcHigher D e φ 2).map (shriekGenMap ℓ (bcJ₀ D e j₀ φ) (k ≫ j) ν))
        Finite (Set.range m') ∧ Nat.card (Set.range m') ≤ ℓ ^ (ν + 1) := by

  dsimp only
  obtain ⟨N, jN, hN, yN, hpN, H₀⟩ :=
    relStep_exists_neighbourhood_constant_h0 ℓ K hℓ D e u hu j₀ w₀ hw₀ s hws ν x
  have HO := isPullback_iterated j₀ e D.f (Spec.map (CommRingCat.ofHom (algebraMap B (OSh s))))
  have : IsAffine (bcW₀ D e j₀ (algebraMap B (OSh s))) := IsAffine.of_isIso HO.isoPullback.hom
  obtain ⟨l, iP, iW, iW₀, hP, hJ, hI, _, V, hV, vJ, hVJ, r, hr, ⟨y, hy⟩⟩ :=
    WeilConjectures.Etale.exists_affine_stage_refinement_bcW0 D e j₀ s jN yN
  have hg : Etale (pullback.snd vJ iW₀) := inferInstanceAs (Etale (pullback.snd vJ iW₀))
  have hpt : pullback.fst j₀ _ ((pullback.snd vJ iW₀) y) = w₀ := by
    change pullback.fst j₀ _ ((pullback.snd vJ iW₀) y) = w₀
    rw [← hr, Scheme.Hom.comp_apply, hy]
    exact hpN
  have hv : IsPullback iW₀ (bcPi D e j₀ (algebraMap B (OSh s))) ((bcJ₀ D e j₀ (RSL.phi s l)) ≫ (bcE D e (RSL.phi s l)) ≫ (pullback.snd D.f (Spec.map (CommRingCat.ofHom (RSL.phi s l))))) (Spec.map (RSL.psi s l)) := hI.paste_vert (hJ.paste_vert hP)
  have hk : IsPullback (pullback.fst vJ iW₀) (pullback.snd vJ iW₀) vJ iW₀ := IsPullback.of_hasPullback _ _
  have hR : ∀ z : (const (fib (algPt (Spec (OSh s)) x) (bcPi D e j₀ (algebraMap B (OSh s)))) (Lam.{0} ℓ ν)).H 0,
      ∃ d : (const _ (Lam.{0} ℓ ν)).H 0,
        pullbackH (fibMap (algPt (Spec (OSh s)) x) (bcPi D e j₀ (algebraMap B (OSh s))) (pullback.snd vJ iW₀)) (Lam.{0} ℓ ν) 0 z =
          pullbackH (pullback.snd ((pullback.snd vJ iW₀) ≫ (bcPi D e j₀ (algebraMap B (OSh s)))) (algPt (Spec (OSh s)) x)) (Lam.{0} ℓ ν) 0 d := by
    intro z
    obtain ⟨d, hd⟩ := H₀ z
    refine ⟨d, ?_⟩
    have hd' : pullbackH (fibMap (algPt (Spec (OSh s)) x) (bcPi D e j₀ (algebraMap B (OSh s))) jN) (Lam.{0} ℓ ν) 0 z =
        pullbackH (pullback.snd (jN ≫ (bcPi D e j₀ (algebraMap B (OSh s)))) (algPt (Spec (OSh s)) x)) (Lam.{0} ℓ ν) 0 d := hd
    change r ≫ jN = (pullback.snd vJ iW₀) at hr
    rw [← hr, ← fibMapComp_fac (algPt (Spec (OSh s)) x) (bcPi D e j₀ (algebraMap B (OSh s))) r jN, pullbackH_comp, hd', ← pullbackH_comp,
      fibMapComp_snd]
  obtain ⟨d₁, d₂, hF⟩ := fib_iso_nested (pullback.snd D.f (Spec.map (CommRingCat.ofHom (RSL.phi s l)))) (bcE D e (RSL.phi s l)) (bcJ₀ D e j₀ (RSL.phi s l)) vJ (Spec.map (RSL.psi s l)) (algPt (Spec (OSh s)) x) (bcPi D e j₀ (algebraMap B (OSh s))) iW₀ hv (pullback.snd vJ iW₀) _ hk
  have hp0 : IsAffineHom (pullback.fst D.f (Spec.map (CommRingCat.ofHom (RSL.phi s l)))) :=
    MorphismProperty.pullback_fst _ _ inferInstance
  have hp1 : IsAffineHom (pullback.fst e (pullback.fst D.f (Spec.map (CommRingCat.ofHom (RSL.phi s l))))) :=
    MorphismProperty.pullback_fst _ _ hp0
  have : IsAffine (bcW D e (RSL.phi s l)) := isAffine_of_isAffineHom (pullback.fst e (pullback.fst D.f (Spec.map (CommRingCat.ofHom (RSL.phi s l)))))
  have : IsAffine (bcW₀ D e j₀ (RSL.phi s l)) := inferInstance
  have hG : IsAffine (pullback vJ iW₀) := inferInstance
  have hsm : SmoothOfRelativeDimension 1 (e ≫ D.f) := by
    rw [hu]
    have := WeilConjectures.TraceFormula.Finiteness.smoothOfRelativeDimension_SpecMap_C B
    exact inferInstanceAs (SmoothOfRelativeDimension (0 + 1) (u ≫ piA1 B))
  have Hlat := relStep_finite_degree2_image_at_stage ℓ K hℓ D e j₀ s l x vJ ν (by
    exact constant_h0_of_iso_square_fin ℓ ν _ _ _ _ d₁ d₂ hF hR)
  have Ht := relStep_finite_image2_of_stage_strictHenselization ℓ D e j₀ s ν x l iP iW iW₀ hP hJ hI vJ Hlat
  exact ⟨_, (pullback.snd vJ iW₀), hg, y, hG, hpt, Ht, relStep_finite_image2_bound_refinement ℓ D e j₀ s ν x l iP iW iW₀ hP hJ hI vJ Ht⟩

end WeilConjectures.Etale
end

end
