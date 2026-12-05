-- Prove2me | solution 1 for WeilConjectures.Etale.extQEquiv_pullbackExt
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T05:12:56.153007+00:00
-- url     : https://prove2.me/submissions/6550177d-ab26-452c-a898-c8971d2cd768

import Mathlib
import Definitions.hex_a8.hex_19.Def_WeilConjectures_PoincareDuality_CurveTraceExtDual

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.extQEquiv_pullbackExt`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality.ExtQ

open WeilConjectures.Etale WeilConjectures.Etale.ExtTors
open WeilConjectures.TraceFormula.Assembly (iotaLam mulEll mulEll_intCast)

set_option backward.isDefEq.respectTransparency.types false

variable (ℓ : ℕ) [Fact ℓ.Prime]

variable (X : Scheme.{0})

lemma jIso_hom_ι (ν : ℕ) :
    (jIso ℓ X ν).hom ≫ kernel.ι ((ℓ ^ (ν + 1)) • 𝟙 (qSh ℓ X)) = (F X).map (iotaQ ℓ ν) := by
  have := SQ_mono ℓ ν
  rw [jIso, Iso.trans_hom, Category.assoc, kernelIsoOfEq_hom_comp_ι]
  exact IsLimit.conePointUniqueUpToIso_hom_comp _ _ WalkingParallelPair.zero

end WeilConjectures.PoincareDuality.ExtQ
end

end

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.PoincareDuality

namespace WeilConjectures.Etale.RSCoef4

open WeilConjectures.Etale.ExtTors WeilConjectures.Etale.LambdaInj

universe w v u

section Generic

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] [EnoughInjectives C]
  {D : Type u} [Category.{v} D] [Abelian D] [HasExt.{w} D] [EnoughInjectives D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

omit [HasExt C] [EnoughInjectives C] [HasExt D] [EnoughInjectives D] [PreservesFiniteLimits F]
  [PreservesFiniteColimits F] in
private lemma F_nsmul' (m : ℕ) (G : C) : F.map (m • 𝟙 G) = m • 𝟙 (F.obj G) := by
  rw [Functor.map_nsmul, CategoryTheory.Functor.map_id]

omit [HasExt C] [EnoughInjectives C] [HasExt D] [EnoughInjectives D] in
private lemma epi_F' (m : ℕ) {G : C} (hG : Epi (m • 𝟙 G)) : Epi (m • 𝟙 (F.obj G)) := by
  rw [← F_nsmul']; infer_instance

private def tIso' (m : ℕ) (G : C) : F.obj (tors G m) ≅ tors (F.obj G) m :=
  PreservesKernel.iso F (m • 𝟙 G) ≪≫ kernelIsoOfEq (F_nsmul' F m G)

omit [HasExt C] [EnoughInjectives C] [HasExt D] [EnoughInjectives D] [PreservesFiniteColimits F] in
@[reassoc]
private lemma tIso'_hom_ι (m : ℕ) (G : C) :
    (tIso' F m G).hom ≫ kernel.ι (m • 𝟙 (F.obj G)) = F.map (kernel.ι (m • 𝟙 G)) := by
  rw [tIso', Iso.trans_hom, Category.assoc, kernelIsoOfEq_hom_comp_ι, PreservesKernel.iso_hom,
    kernelComparison_comp_ι]

omit [HasExt C] [EnoughInjectives C] [HasExt D] [EnoughInjectives D] [PreservesFiniteColimits F] in
private lemma tIso'_nat (m : ℕ) {G H : C} (f : G ⟶ H) :
    F.map (torsMap m f) ≫ (tIso' F m H).hom = (tIso' F m G).hom ≫ torsMap m (F.map f) := by
  rw [← cancel_mono (kernel.ι (m • 𝟙 (F.obj H)))]
  simp only [Category.assoc]
  rw [tIso'_hom_ι, torsMap_ι, ← Category.assoc, tIso'_hom_ι, ← F.map_comp, torsMap_ι, F.map_comp]

variable {n : ℕ} {A B : C} (π : B ⟶ A) (hπ : (n • 𝟙 B) ≫ π = 0)
  (hA : (ShortComplex.mk _ _ hπ).ShortExact) (hInj : ∀ I : C, Injective I → Epi (n • 𝟙 I))
  {A' B' : D} (π' : B' ⟶ A') (hπ' : (n • 𝟙 B') ≫ π' = 0)
  (hA' : (ShortComplex.mk _ _ hπ').ShortExact) (hInj' : ∀ I : D, Injective I → Epi (n • 𝟙 I))
  (cA : F.obj A ≅ A') (cB : F.obj B ≅ B')

private def tT' (G : C) {s : ℕ} (x : Ext.{w} A G s) : Ext.{w} A' (F.obj G) s :=
  (Ext.mk₀ cA.inv).comp (x.mapExactFunctor F) (zero_add s)

private def tU' (G : C) {s : ℕ} (u : Ext.{w} B (tors G n) s) : Ext.{w} B' (tors (F.obj G) n) s :=
  (Ext.mk₀ cB.inv).comp ((u.mapExactFunctor F).comp (Ext.mk₀ (tIso' F n G).hom) (add_zero s))
    (zero_add s)

private theorem stage_map' (hc : π' ≫ cA.inv = cB.inv ≫ F.map π) (s : ℕ) :
    ∀ (G : C) (hG : Epi (n • 𝟙 G)) (x : Ext.{w} A G s),
      (stage π' hπ' hA' hInj' s).e (F.obj G) (epi_F' F n hG) (tT' F cA G x) =
        tU' F cB G ((stage π hπ hA hInj s).e G hG x) := by
  induction s with
  | zero =>
    intro G hG x
    obtain ⟨a, rfl⟩ := (Ext.mk₀_bijective A G).2 x
    simp only [tT', tU']
    rw [Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀, stage_zero_e_mk₀, stage_zero_e_mk₀,
      Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀]
    congr 1
    rw [← cancel_mono (kernel.ι (n • 𝟙 (F.obj G)))]
    simp only [phi0_ι, Category.assoc, tIso'_hom_ι]
    rw [← F.map_comp, phi0_ι, F.map_comp, ← Category.assoc, hc, Category.assoc]
  | succ s ih =>
    intro G hG x
    have hG' := epi_nsmul_cokernel (hInj (Injective.under G) inferInstance)
    obtain ⟨y, rfl⟩ := deltaT_surjective (A := A) (s := s) G x
    have hSF : (ShortComplex.mk (F.map (Injective.ι G)) (F.map (cokernel.π (Injective.ι G)))
        (by rw [← F.map_comp, cokernel.condition, F.map_zero])).ShortExact :=
      (hull_shortExact G).map_of_exact F
    have e1 : tT' F cA G (deltaT G y) = (tT' F cA _ y).comp hSF.extClass rfl := by
      simp only [tT', postcomp_apply', Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass]
      exact (Ext.comp_assoc _ _ _ _ _ (by omega)).symm
    rw [e1, stage_delta π' hπ' hA' hInj' s hSF (epi_F' F n hG) (epi_F' F n hG'), ih _ hG',
      stage_succ_e]
    have htF : (ShortComplex.mk (F.map (torsMap n (Injective.ι G)))
        (F.map (torsMap n (cokernel.π (Injective.ι G))))
        (by rw [← F.map_comp, ← torsMap_comp, cokernel.condition, torsMap_zero,
          F.map_zero])).ShortExact :=
      (torsSC_shortExact n (hull_shortExact G) hG).map_of_exact F
    have hmE : (torsSC_shortExact n (hull_shortExact G) hG).extClass.mapExactFunctor F =
        htF.extClass :=
      Ext.mapExactFunctor_extClass F _
    have hnt := htF.extClass_naturality (torsSC_shortExact n hSF (epi_F' F n hG))
      { τ₁ := (tIso' F n G).hom, τ₂ := (tIso' F n (Injective.under G)).hom,
        τ₃ := (tIso' F n (cokernel (Injective.ι G))).hom
        comm₁₂ := (tIso'_nat F n _).symm
        comm₂₃ := (tIso'_nat F n _).symm }
    dsimp only at hnt
    simp only [tU', postcomp_apply', Ext.mapExactFunctor_comp, hmE]
    rw [Ext.comp_assoc (Ext.mk₀ cB.inv) _ _ (zero_add s) (rfl : s + 1 = s + 1) (by omega),
      comp_mk₀_assoc, Ext.comp_assoc_of_third_deg_zero, hnt]

end Generic

end WeilConjectures.Etale.RSCoef4

open WeilConjectures.Etale.RSCoef4 WeilConjectures.Etale.ExtTors WeilConjectures.PoincareDuality.ExtQ in
open WeilConjectures WeilConjectures.Etale in

/-- The identification $\operatorname{Ext}^s(\Lambda,Q)\cong H^s(\Lambda)$ commutes with restriction -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime]
    {X Y : Scheme.{0}} (g : Y ⟶ X) (ν s : ℕ) (y : Ext (const X (Lam.{0} ℓ ν)) (qSh ℓ X) s) :
    extQEquiv ℓ Y ν s (pullbackExt g (Lam.{0} ℓ ν) (qAb ℓ) s y) =
      pullbackFin ℓ g ν s (extQEquiv ℓ X ν s y) := by
  have hnatπ := (smallEtalePullbackConstantIso g).hom.naturality (piAb ℓ ν)
  have hnatQ := (smallEtalePullbackConstantIso g).hom.naturality (iotaQ ℓ ν)
  simp only [Functor.comp_map] at hnatπ hnatQ
  have hc : piSh ℓ Y ν ≫ (constIso g (Lam.{0} ℓ ν)).inv =
      (constIso g ZAb).inv ≫ (smallEtalePullback g).map (piSh ℓ X ν) := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact hnatπ.symm
  have hQ := epi_q ℓ X ν
  have hQY := epi_q ℓ Y ν
  have hFQ := epi_F' (smallEtalePullback g) (ℓ ^ (ν + 1)) hQ
  have h1 : pullbackExt g (Lam.{0} ℓ ν) (qAb ℓ) s y =
      (tT' (smallEtalePullback g) (constIso g (Lam.{0} ℓ ν)) (qSh ℓ X) y).comp
        (Ext.mk₀ (constIso g (qAb ℓ)).hom) (add_zero s) := by
    simp only [tT', Ext.comp_assoc_of_third_deg_zero]
    rfl
  have h2 : (smallEtalePullback g).map (jIso ℓ X ν).hom ≫
      (tIso' (smallEtalePullback g) (ℓ ^ (ν + 1)) (qSh ℓ X)).hom ≫
        torsMap _ (constIso g (qAb ℓ)).hom =
      (constIso g (Lam.{0} ℓ ν)).hom ≫ (jIso ℓ Y ν).hom := by
    rw [← cancel_mono (kernel.ι ((ℓ ^ (ν + 1)) • 𝟙 (qSh ℓ Y)))]
    simp only [Category.assoc, torsMap_ι]
    rw [tIso'_hom_ι_assoc, ← Functor.map_comp_assoc, jIso_hom_ι, jIso_hom_ι]
    exact hnatQ
  have key : (tIso' (smallEtalePullback g) (ℓ ^ (ν + 1)) (qSh ℓ X)).hom ≫
      torsMap _ (constIso g (qAb ℓ)).hom ≫ (jIso ℓ Y ν).inv =
      (smallEtalePullback g).map (jIso ℓ X ν).inv ≫ (constIso g (Lam.{0} ℓ ν)).hom := by
    rw [← Category.assoc, Iso.comp_inv_eq, Category.assoc]
    exact (Iso.eq_inv_comp ((smallEtalePullback g).mapIso (jIso ℓ X ν))).2 h2
  show ((stg ℓ Y ν s).e (qSh ℓ Y) hQY (pullbackExt g (Lam.{0} ℓ ν) (qAb ℓ) s y)).comp
      (Ext.mk₀ (jIso ℓ Y ν).inv) (add_zero s) =
    pullbackExt g ZAb (Lam.{0} ℓ ν) s
      (((stg ℓ X ν s).e (qSh ℓ X) hQ y).comp (Ext.mk₀ (jIso ℓ X ν).inv) (add_zero s))
  rw [h1, (stg ℓ Y ν s).nat _ _ hFQ hQY (constIso g (qAb ℓ)).hom,
    stage_map' (smallEtalePullback g) (piSh ℓ X ν) (piSh_zero ℓ X ν) (piSh_shortExact ℓ X ν)
      (inj_epi ℓ X ν) (piSh ℓ Y ν) (piSh_zero ℓ Y ν) (piSh_shortExact ℓ Y ν) (inj_epi ℓ Y ν)
      (constIso g (Lam.{0} ℓ ν)) (constIso g ZAb) hc s (qSh ℓ X) hQ y]
  simp only [tU', pullbackExt, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Ext.mapExactFunctor_comp,
    Ext.mapExactFunctor_mk₀, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, Category.assoc]
  rw [key]
end

end
