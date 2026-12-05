-- Prove2me | solution 1 for WeilConjectures.Etale.lerayShriekCorner_innerIdentity_qfTrace
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T08:39:09.610483+00:00
-- url     : https://prove2.me/submissions/b52d7965-68da-4943-bdfb-5108ea0572f5

import Mathlib
import Theorems.hex_f5.hex_41.Thm_AlgebraicGeometry_section_is_closed_immersion
import Theorems.hex_98.hex_0d.Thm_WeilConjectures_Etale_finiteFirst_isLE_composite
import Theorems.hex_02.hex_c3.Thm_WeilConjectures_Etale_finiteFirst_isLE_first
import Theorems.hex_bc.hex_3b.Thm_WeilConjectures_Etale_finiteFirst_isLE_second
import Theorems.hex_a6.hex_d0.Thm_WeilConjectures_Etale_finiteFirst_levelDiagram
import Theorems.hex_4d.hex_8c.Thm_WeilConjectures_Etale_finiteFirst_torsion_composite
import Theorems.hex_73.hex_8f.Thm_WeilConjectures_Etale_finiteFirst_torsion_second
import Theorems.hex_34.hex_44.Thm_WeilConjectures_Etale_lerayShriekCorner_assoc
import Theorems.hex_18.hex_16.Thm_WeilConjectures_Etale_lerayShriekCorner_crossNat
import Theorems.hex_a0.hex_e0.Thm_WeilConjectures_Etale_lerayShriekCorner_identity_qfTrace_zero

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.lerayShriekCorner_innerIdentity_qfTrace`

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

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

local notation "Sp" => DerivedCategory.Plus.singleFunctor

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

private theorem ci_abs {D 𝒳 𝒴 : Type*} [Category* D] [Category* 𝒳] [Category* 𝒴]
    (G : D ⥤ 𝒳) (Hm H1 : ℕ → 𝒳 ⥤ 𝒳) (Hir : ℕ → 𝒳 ⥤ 𝒴) (d : ℕ)
    (E1 E1' : G ⋙ Hir (2 * ((d + 0) + 0)) ≅ G ⋙ Hm (2 * 0) ⋙ Hir (2 * (d + 0)))
    (EG EG' : (G ⋙ Hm (2 * 0)) ⋙ Hir (2 * (d + 0)) ≅ (G ⋙ Hm (2 * 0)) ⋙ H1 (2 * 0) ⋙ Hir (2 * d))
    (EW EW' : G ⋙ Hir (2 * (d + 0)) ≅ G ⋙ H1 (2 * 0) ⋙ Hir (2 * d))
    (cA cA' : G ⋙ H1 (2 * (0 + 0)) ≅ G ⋙ Hm (2 * 0) ⋙ H1 (2 * 0))
    (x : D) (s : (Hm (2 * 0)).obj (G.obj x) ⟶ G.obj x)
    (hs1 : E1.hom ≫ (Functor.associator _ _ _).inv ≫ EG.hom ≫ (Functor.associator _ _ _).hom =
      EW.hom ≫ (Functor.associator _ _ _).inv ≫ Functor.whiskerRight cA.hom (Hir (2 * d)) ≫
        (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft G (Functor.associator _ _ _).hom)
    (hcross : (Hir (2 * (d + 0))).map (X := (G ⋙ Hm (2 * 0)).obj x) (Y := G.obj x) s ≫ EW'.hom.app x =
      EG'.hom.app x ≫ (Hir (2 * d)).map ((H1 (2 * 0)).map (X := (G ⋙ Hm (2 * 0)).obj x) (Y := G.obj x) s))
    (hIdem : cA'.hom.app x ≫ (H1 (2 * 0)).map s = 𝟙 _)
    (h1 : E1 = E1') (h2 : EG = EG') (h3 : EW = EW') (h4 : cA = cA') :
    E1'.hom.app x ≫ (Hir (2 * (d + 0))).map s = 𝟙 _ := by
  subst h1 h2 h3 h4
  have hx := congrArg (fun t => t.app x) hs1
  simp only [NatTrans.comp_app, Functor.associator_hom_app, Functor.associator_inv_app,
    Functor.whiskerRight_app, Functor.whiskerLeft_app, Category.id_comp, Category.comp_id] at hx
  rw [← cancel_mono (EW.hom.app x), Category.assoc]
  erw [hcross]
  rw [reassoc_of% hx, ← Functor.map_comp]
  erw [hIdem, CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp]

private theorem ci_deg {K : Type} [Field K] [PerfectField K] (ℓ : ℕ) [Fact ℓ.Prime]
    {X Y P : Scheme.{0}} (wE : Y ⟶ Spec (.of K)) (i : X ⟶ P) [IsOpenImmersion i] (r : P ⟶ Y) [IsProper r]
    {u : X ⟶ X} [Flat u] [LocallyOfFinitePresentation u] (m : Model u) [IsFinite m.p]
    [LocallyOfFiniteType (r ≫ wE)] [TopologicalSpace.NoetherianSpace X] [IsLocallyNoetherian Y]
    (hr : LocallyProjective K r) (hm : LocallyProjective K m.p) (h : i ≫ r = ((m.j ≫ m.p) ≫ i) ≫ r)
    {n n' : ℕ} (hn : n = n')
    (hd : ∀ s : Y, topologicalKrullDim ↥((i ≫ r).base ⁻¹' {s}) ≤ n)
    (hd' : ∀ s : Y, topologicalKrullDim ↥((i ≫ r).base ⁻¹' {s}) ≤ n') (hE : IsUnit (ℓ : Γ(Y, ⊤)))
    [∀ x, ((lerayShriekAb m.j m.p).obj ((CurveTr.Dsh ℓ X ⋙ Sp _ 0).obj x)).IsLE ((2 * 0 : ℕ) : ℤ)]
    (ν : ℕ)
    (H : (lerayShriekCorner wE i r i r m.j m.p hr hr hm h n 0 ℓ hd hE (CurveTr.Dsh ℓ X)
        (constantLevelComplex_isLevel ℓ X) (fun x b => constantLevelShriek_isPrimary ℓ m.j m.p x b)).hom.app ν ≫
      (RfShriek.higher i r (2 * n)).map (X := (RfShriek.higher m.j m.p (2 * 0)).obj ((CurveTr.Dsh ℓ X).obj ν))
        (Y := (CurveTr.Dsh ℓ X).obj ν) ((qfTraceConst m).app ((CurveTr.Lseq ℓ).obj ν)) = 𝟙 _) :
    (lerayShriekCorner wE i r i r m.j m.p hr hr hm h n' 0 ℓ hd' hE (CurveTr.Dsh ℓ X)
        (constantLevelComplex_isLevel ℓ X) (fun x b => constantLevelShriek_isPrimary ℓ m.j m.p x b)).hom.app ν ≫
      (RfShriek.higher i r (2 * n')).map ((qfTraceConst m).app ((CurveTr.Lseq ℓ).obj ν) :
        (RfShriek.higher m.j m.p (2 * 0)).obj ((CurveTr.Dsh ℓ X).obj ν) ⟶ (CurveTr.Dsh ℓ X).obj ν) = 𝟙 _ := by
  subst hn
  exact H

set_option backward.isDefEq.respectTransparency.types false in

/-- Leray corner with a finite model of the identity as inner step, followed by its degree-zero trace -/
theorem _root_.solution {K : Type} [Field K] [PerfectField K] (ℓ : ℕ) [Fact ℓ.Prime]
    {X Y P : Scheme.{0}} (wE : Y ⟶ Spec (.of K)) (i : X ⟶ P) [IsOpenImmersion i] (r : P ⟶ Y) [IsProper r]
    {u : X ⟶ X} [Flat u] [LocallyOfFinitePresentation u] (hu : u = 𝟙 X) (m : Model u) [IsFinite m.p]
    [LocallyOfFiniteType (r ≫ wE)] [TopologicalSpace.NoetherianSpace X] [IsLocallyNoetherian Y]
    (hr : LocallyProjective K r) (hm : LocallyProjective K m.p) (h : i ≫ r = ((m.j ≫ m.p) ≫ i) ≫ r) (e : ℕ)
    (he : ∀ s : Y, topologicalKrullDim ↥((i ≫ r).base ⁻¹' {s}) ≤ e) (hE : IsUnit (ℓ : Γ(Y, ⊤)))
    [∀ x, ((lerayShriekAb m.j m.p).obj ((CurveTr.Dsh ℓ X ⋙ Sp _ 0).obj x)).IsLE ((2 * 0 : ℕ) : ℤ)]
    (ν : ℕ) :
    (lerayShriekCorner wE i r i r m.j m.p hr hr hm h e 0 ℓ he hE (CurveTr.Dsh ℓ X)
        (constantLevelComplex_isLevel ℓ X) (fun x b => constantLevelShriek_isPrimary ℓ m.j m.p x b)).hom.app ν ≫
      (RfShriek.higher i r (2 * e)).map ((qfTraceConst m).app ((CurveTr.Lseq ℓ).obj ν) :
        (RfShriek.higher m.j m.p (2 * 0)).obj ((CurveTr.Dsh ℓ X).obj ν) ⟶ (CurveTr.Dsh ℓ X).obj ν) =
    𝟙 _ := by

  have hmfac : m.j ≫ m.p = 𝟙 X := m.fac.trans hu
  haveI : IsIso (m.j ≫ m.p) := by rw [hmfac]; infer_instance
  haveI : Flat (m.j ≫ m.p) := inferInstance
  haveI : LocallyOfFinitePresentation (m.j ≫ m.p) := inferInstance
  haveI : IsClosedImmersion m.j := section_is_closed_immersion m.p m.j hmfac
  haveI : LocallyOfFiniteType (i ≫ r) := inferInstance
  haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (i ≫ r)
  haveI : LocallyOfFiniteType (i ≫ r ≫ wE) := inferInstance
  haveI : LocallyOfFiniteType (𝟙 X ≫ i ≫ r ≫ wE) := inferInstance
  have hId : LocallyProjective K (𝟙 X) := WeilConjectures.TraceFormula.Glue.locallyProjective_of_isClosedImmersion K (i ≫ r ≫ wE) (𝟙 X)
  have hEX : IsUnit (ℓ : Γ(X, ⊤)) := by
    have := hE.map (i ≫ r).appTop.hom
    rwa [map_natCast] at this
  have he₀ (s : X) : topologicalKrullDim ↥((𝟙 X ≫ 𝟙 X).base ⁻¹' {s}) ≤ (0 : ℕ) := by
    have hdis := (𝟙 X ≫ 𝟙 X).isDiscrete_preimage_singleton s
    have : DiscreteTopology ↥((𝟙 X ≫ 𝟙 X).base ⁻¹' {s}) := isDiscrete_iff_discreteTopology.mp hdis
    exact topologicalKrullDim_zero_of_discreteTopology _
  have hem (s : X) : topologicalKrullDim ↥((m.j ≫ m.p).base ⁻¹' {s}) ≤ (0 : ℕ) := by
    have hdis := (m.j ≫ m.p).isDiscrete_preimage_singleton s
    have : DiscreteTopology ↥((m.j ≫ m.p).base ⁻¹' {s}) := isDiscrete_iff_discreteTopology.mp hdis
    exact topologicalKrullDim_zero_of_discreteTopology _
  have h₂ : i ≫ r = ((𝟙 X ≫ 𝟙 X) ≫ i) ≫ r := by simp
  have h₄ : 𝟙 X ≫ 𝟙 X = ((m.j ≫ m.p) ≫ 𝟙 X) ≫ 𝟙 X := by rw [hmfac]; simp

  haveI : ∀ x, ((lerayShriekAb (𝟙 X) (𝟙 X)).obj (((CurveTr.Dsh ℓ X ⋙ RfShriek.higher m.j m.p (2 * 0)) ⋙
      Sp _ 0).obj x)).IsLE ((2 * 0 : ℕ) : ℤ) :=
    fun x => finiteFirst_isLE_second ℓ m.j m.p (𝟙 X) (𝟙 X) hId 0 he₀ hEX x
  haveI : ∀ x, ((lerayShriekAb (𝟙 X) (𝟙 X)).obj ((CurveTr.Dsh ℓ X ⋙ Sp _ 0).obj x)).IsLE ((2 * 0 : ℕ) : ℤ) :=
    fun x => finiteFirst_isLE_first ℓ (𝟙 X) (𝟙 X) x
  haveI : ∀ x, ((lerayShriekAb (𝟙 X) (𝟙 X)).obj ((lerayShriekAb m.j m.p).obj
      ((CurveTr.Dsh ℓ X ⋙ Sp _ 0).obj x))).IsLE ((2 * 0 : ℕ) : ℤ) :=
    fun x => finiteFirst_isLE_composite ℓ m.j m.p (𝟙 X) (𝟙 X) hId 0 he₀ hEX x

  have he0 (s : Y) : topologicalKrullDim ↥((i ≫ r).base ⁻¹' {s}) ≤ (e + 0 : ℕ) := he s
  refine ci_deg ℓ wE i r m hr hm h (Nat.add_zero e) he0 he hE ν ?_
  have hs1 := (lerayShriekCorner_assoc wE i r m.j m.p i r (𝟙 X) (𝟙 X) i r (𝟙 X) (𝟙 X)
      hr hm hr hId hr hId h h₂ h₂ h₄ e 0 ℓ he0 he he₀ hE hEX (CurveTr.Dsh ℓ X)
      (constantLevelComplex_isLevel ℓ X) (finiteFirst_levelDiagram ℓ m.j m.p)
      (fun x b => constantLevelShriek_isPrimary ℓ m.j m.p x b)
      (fun x b => finiteFirst_torsion_second ℓ (i ≫ r ≫ wE) m.j m.p (𝟙 X) (𝟙 X) (𝟙 X) (𝟙 X) hm hId hId h₄ x b)
      (fun x b => constantLevelShriek_isPrimary ℓ (𝟙 X) (𝟙 X) x b)
      (fun x b => finiteFirst_torsion_composite ℓ (i ≫ r ≫ wE) m.j m.p (𝟙 X) (𝟙 X) (𝟙 X) (𝟙 X) hm hId hId h₄ x b))
  have hc := (lerayShriekCorner_crossNat wE i r i r (𝟙 X) (𝟙 X) hr hr hId h₂ e 0 ℓ he hE
      (CurveTr.Dsh ℓ X ⋙ RfShriek.higher m.j m.p (2 * 0)) (finiteFirst_levelDiagram ℓ m.j m.p)
      (fun x b => finiteFirst_torsion_second ℓ (i ≫ r ≫ wE) m.j m.p (𝟙 X) (𝟙 X) (𝟙 X) (𝟙 X) hm hId hId h₄ x b)
      (CurveTr.Dsh ℓ X) (constantLevelComplex_isLevel ℓ X)
      (fun x b => constantLevelShriek_isPrimary ℓ (𝟙 X) (𝟙 X) x b) (x₁ := ν) (x₂ := ν)
      ((qfTraceConst m).app ((CurveTr.Lseq ℓ).obj ν) :
        (RfShriek.higher m.j m.p (2 * 0)).obj ((CurveTr.Dsh ℓ X).obj ν) ⟶ (CurveTr.Dsh ℓ X).obj ν))
  have h0 := (lerayShriekCorner_identity_qfTrace_zero ℓ (i ≫ r ≫ wE) m hId hm h₄ he₀ hem hEX ν)
  refine ci_abs (CurveTr.Dsh ℓ X) (RfShriek.higher m.j m.p) (RfShriek.higher (𝟙 X) (𝟙 X))
    (RfShriek.higher i r) e _ _ _ _ _ _ _ _ ν ((qfTraceConst m).app ((CurveTr.Lseq ℓ).obj ν) :
      (RfShriek.higher m.j m.p (2 * 0)).obj ((CurveTr.Dsh ℓ X).obj ν) ⟶ (CurveTr.Dsh ℓ X).obj ν)
    hs1 hc h0 ?_ ?_ ?_ ?_
  · rfl
  · rfl
  · rfl
  · rfl

end WeilConjectures.Etale
end

end
