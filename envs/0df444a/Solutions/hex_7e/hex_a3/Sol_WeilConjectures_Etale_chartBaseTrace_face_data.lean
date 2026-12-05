-- Prove2me | solution 1 for WeilConjectures.Etale.chartBaseTrace_face_data
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-05T07:10:59.078202+00:00
-- url     : https://prove2.me/submissions/df7e0a88-64ef-47a7-bda4-a89af8e01411

import Mathlib
import Theorems.hex_02.hex_c3.Thm_WeilConjectures_Etale_finiteFirst_isLE_first
import Theorems.hex_df.hex_1c.Thm_WeilConjectures_Etale_lerayShriekCorner_open_app_of_zeroObjIso
import Theorems.hex_31.hex_8c.Thm_WeilConjectures_Etale_relativeChartAt_restrict_corner

set_option maxHeartbeats 400000

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.chartBaseTrace_face_data`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.TraceFormula.Glue

open WeilConjectures.ProjLine WeilConjectures.TraceFormula.Additivity WeilConjectures.TraceFormula.Proj

set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] MvPolynomial.gradedAlgebra ULift.algebra'

theorem locallyProjective_of_isClosedImmersion (K : Type) [Field K] {X V : Scheme.{0}}
    (g : V ⟶ Spec (.of K)) [LocallyOfFiniteType g] (i : X ⟶ V) [IsClosedImmersion i] :
    LocallyProjective K i := by
  have h := ModEll.PNHc.locallyProjective_of_closed K g 0
    (i ≫ inv (pullback.snd (ProjSpace.π K 0) g))
  rwa [Category.assoc, IsIso.inv_hom_id, Category.comp_id] at h

end WeilConjectures.TraceFormula.Glue
end

end

section

set_option autoImplicit false

set_option Elab.async false

set_option linter.style.haveILetI false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

local notation "Sp" => DerivedCategory.Plus.singleFunctor
local notation "Hp" => DerivedCategory.Plus.homologyFunctor

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in

private theorem fc_gen {K : Type} [Field K] [PerfectField K] {X Y S Q : Scheme.{0}}
    (w : S ⟶ Spec (.of K)) (ι : X ⟶ Y) [IsOpenImmersion ι]
    (k : Y ⟶ Q) [IsOpenImmersion k] (q : Q ⟶ S) [IsProper q]
    [LocallyOfFiniteType (q ≫ w)] [TopologicalSpace.NoetherianSpace X] [IsLocallyNoetherian S]
    (hq : LocallyProjective K q) (hr : LocallyProjective K (𝟙 Y))
    (h : (ι ≫ k) ≫ q = ((ι ≫ 𝟙 Y) ≫ k) ≫ q) (ℓ : ℕ)
    (d : ℕ) (hd : ∀ s : S, topologicalKrullDim ↥((k ≫ q).base ⁻¹' {s}) ≤ (d + 0 : ℕ)) (hS : IsUnit (ℓ : Γ(S, ⊤)))
    {D : Type*} [Category* D] (G : D ⥤ SmallEtaleAbelianSheaf X)
    (hG : LerayLevelDiagram (G ⋙ Sp (SmallEtaleAbelianSheaf X) 0))
    [∀ x, ((lerayShriekAb ι (𝟙 Y)).obj ((G ⋙ Sp _ 0).obj x)).IsLE ((2 * 0 : ℕ) : ℤ)]
    (ht : ∀ (x : D) (a : ℤ), ∃ N : ℕ, (ℓ ^ N) • 𝟙 ((Hp _ a).obj
      ((lerayShriekAb ι (𝟙 Y)).obj ((G ⋙ Sp _ 0).obj x))) = 0) (x : D) :
    @Eq (((G ⋙ shriek (ι ≫ k) ⋙ higherDirectImage q (2 * (d + 0 + 0))).obj x) ⟶
        ((G ⋙ RfShriek.higher ι (𝟙 Y) (2 * 0) ⋙ RfShriek.higher k q (2 * (d + 0))).obj x))
      ((lerayShriekCorner w (ι ≫ k) q k q ι (𝟙 Y) hq hq hr h (d + 0) 0 ℓ hd hS G hG ht).hom.app x)
      (@CategoryStruct.comp _ _ ((G ⋙ shriek (ι ≫ k) ⋙ higherDirectImage q (2 * (d + 0 + 0))).obj x) _
        ((G ⋙ RfShriek.higher ι (𝟙 Y) (2 * 0) ⋙ RfShriek.higher k q (2 * (d + 0))).obj x)
        ((higherDirectImage q (2 * (d + 0 + 0))).map ((shriekCompIso ι k).hom.app (G.obj x)))
        ((higherDirectImage q (2 * (d + 0))).map ((shriek k).map
          ((higherDirectImageZeroIso (𝟙 Y) ≪≫ smallEtalePushforwardId Y).inv.app ((shriek ι).obj (G.obj x)))))) := by
  have h' := lerayShriekCorner_open_app_of_zeroObjIso w ι k q hq hr h ℓ (d + 0) hd hS G hG ht x
  rw [show (rfShriekObjIso (ι ≫ k) q (2 * (d + 0 + 0)) (G.obj x)).hom = 𝟙 _ from rfl, Category.id_comp,
    show (rfShriekZeroObjIso ι (G.obj x)).inv = 𝟙 _ from rfl, CategoryTheory.Functor.map_id, Category.comp_id] at h'
  exact h'

private theorem face_combine {𝒮 : Type*} [Category 𝒮] {L₀ L₁ L₂ L₃ L : 𝒮} {Ec : L₀ ⟶ L₂} {m₁ : L₀ ⟶ L₁}
    {m₂ : L₁ ⟶ L₂} {m₃ : L₂ ⟶ L₃} {t : L₃ ⟶ L} {t' : L₀ ⟶ L} (hc : Ec = m₁ ≫ m₂) (hr : Ec ≫ m₃ ≫ t = t') :
    m₁ ≫ m₂ ≫ m₃ ≫ t = t' := by
  rw [← hr, hc, Category.assoc]

set_option backward.isDefEq.respectTransparency.types false in

/-- Sheaf-level data of the faces of the chart base traces -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K] (hℓ : (ℓ : K) ≠ 0)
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
    @Eq (((CurveTr.Dsh ℓ W' ⋙ higher ({ P := c.P, j := b ≫ c.j, p := c.p, fac := hfc } : Model (b ≫ f)) (2 * d)).obj ν) ⟶ ((CurveTr.Dsh ℓ (Spec (.of K))).obj ν))
      (@CategoryStruct.comp _ _ ((CurveTr.Dsh ℓ W' ⋙ higher ({ P := c.P, j := b ≫ c.j, p := c.p, fac := hfc } : Model (b ≫ f)) (2 * d)).obj ν) ((higherDirectImage c.p (2 * d)).obj ((shriek b ⋙ shriek c.j).obj ((CurveTr.Dsh ℓ W').obj ν))) ((CurveTr.Dsh ℓ (Spec (.of K))).obj ν)
        ((higherDirectImage c.p (2 * d)).map ((shriekCompIso b c.j).hom.app ((CurveTr.Dsh ℓ W').obj ν)))
        (@CategoryStruct.comp _ _ ((higherDirectImage c.p (2 * d)).obj ((shriek b ⋙ shriek c.j).obj ((CurveTr.Dsh ℓ W').obj ν))) ((CurveTr.Dsh ℓ W' ⋙ RfShriek.higher b (𝟙 W) 0 ⋙ RfShriek.higher c.j c.p (2 * d)).obj ν) ((CurveTr.Dsh ℓ (Spec (.of K))).obj ν)
          ((higherDirectImage c.p (2 * d)).map ((shriek c.j).map ((higherDirectImageZeroIso (𝟙 W) ≪≫ smallEtalePushforwardId W).inv.app ((shriek b).obj ((CurveTr.Dsh ℓ W').obj ν)))))
          (@CategoryStruct.comp _ _ ((CurveTr.Dsh ℓ W' ⋙ RfShriek.higher b (𝟙 W) 0 ⋙ RfShriek.higher c.j c.p (2 * d)).obj ν) ((CurveTr.Dsh ℓ W ⋙ higher c (2 * d)).obj ν) ((CurveTr.Dsh ℓ (Spec (.of K))).obj ν)
            ((RfShriek.higher c.j c.p (2 * d)).map ((openCounitLevels ℓ b).app ν))
            ((relativeChartAt ℓ hℓ K d u a ha (relativePolynomialModel K K d) (relativePolynomialModel_locallyProjective K K d) hu c hc).app ν))))
      ((relativeChartAt ℓ hℓ K d (@CategoryStruct.comp _ _ W' W (Spec (.of (MvPolynomial (Fin d) K))) b u) ({ P := a.P, j := b ≫ a.j, p := a.p, fac := hfa } : Model (@CategoryStruct.comp _ _ W' W (Spec (.of (MvPolynomial (Fin d) K))) b u)) ha (relativePolynomialModel K K d) (relativePolynomialModel_locallyProjective K K d) hu' ({ P := c.P, j := b ≫ c.j, p := c.p, fac := hfc } : Model (b ≫ f)) hc).app ν) := by
  haveI : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (@algebraMap K K _ (@CommSemiring.toSemiring K (@CommRing.toCommSemiring K (@Field.toCommRing K _))) _))) := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  haveI : IsLocallyNoetherian (Spec (.of K)) := inferInstance
  haveI : IsLocallyNoetherian (Spec (.of (MvPolynomial (Fin d) K))) := inferInstance
  have hS : IsUnit (ℓ : Γ(Spec (.of K), ⊤)) :=
    isUnit_natCast (Spec.map (CommRingCat.ofHom (@algebraMap K K _ (@CommSemiring.toSemiring K (@CommRing.toCommSemiring K (@Field.toCommRing K _))) _))) ℓ hℓ
  have hY : IsUnit (ℓ : Γ(Spec (.of (MvPolynomial (Fin d) K)), ⊤)) :=
    isUnit_natCast (Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin d) K))) ≫
      Spec.map (CommRingCat.ofHom (@algebraMap K K _ (@CommSemiring.toSemiring K (@CommRing.toCommSemiring K (@Field.toCommRing K _))) _))) ℓ hℓ
  have hιW : LocallyProjective K (𝟙 W) :=
    WeilConjectures.TraceFormula.Glue.locallyProjective_of_isClosedImmersion K
      (c.j ≫ c.p ≫ Spec.map (CommRingCat.ofHom (@algebraMap K K _ (@CommSemiring.toSemiring K (@CommRing.toCommSemiring K (@Field.toCommRing K _))) _))) (𝟙 W)
  have hdc : ∀ s : Spec (.of K), topologicalKrullDim ↥((c.j ≫ c.p).base ⁻¹' {s}) ≤ (d + 0 : ℕ) := by
    intro s; rw [c.fac]; exact hdf s
  have h₁ : (b ≫ c.j) ≫ c.p = ((b ≫ 𝟙 W) ≫ c.j) ≫ c.p := by simp
  haveI : ∀ x, ((lerayShriekAb b (𝟙 W)).obj ((CurveTr.Dsh ℓ W' ⋙ Sp _ 0).obj x)).IsLE ((2 * 0 : ℕ) : ℤ) :=
    fun x => finiteFirst_isLE_first ℓ b (𝟙 W) x
  have hre := relativeChartAt_restrict_corner ℓ hℓ K d b c hc ({ P := c.P, j := b ≫ c.j, p := c.p, fac := hfc } : Model (b ≫ f)) hc
    hS hY hιW hdc h₁ ν _ rfl u hu a ha (relativePolynomialModel K K d) (relativePolynomialModel_locallyProjective K K d)
    (@CategoryStruct.comp _ _ W' W (Spec (.of (MvPolynomial (Fin d) K))) b u) rfl hu' ({ P := a.P, j := b ≫ a.j, p := a.p, fac := hfa } : Model (@CategoryStruct.comp _ _ W' W (Spec (.of (MvPolynomial (Fin d) K))) b u)) rfl ha
  have hfc' := fc_gen (Spec.map (CommRingCat.ofHom (@algebraMap K K _ (@CommSemiring.toSemiring K (@CommRing.toCommSemiring K (@Field.toCommRing K _))) _))) b c.j c.p hc hιW h₁ ℓ d hdc hS
    (CurveTr.Dsh ℓ W') (constantLevelComplex_isLevel ℓ W')
    (fun x b' => constantLevelShriek_isPrimary ℓ b (𝟙 W) x b') ν
  dsimp only [Nat.add_zero, Nat.mul_zero, higher] at hfc' hre
  have hk := (face_combine hfc' hre)
  exact hk

end WeilConjectures.Etale
end

end
