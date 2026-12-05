-- Prove2me | solution 1 for WeilConjectures.Etale.dominatedExchange_const
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T07:24:17.925046+00:00
-- url     : https://prove2.me/submissions/7c9698da-002c-4f7f-8c34-ec7131a4e631

import Mathlib
import Definitions.hex_a9.hex_d8.Def_WeilConjectures_Etale_DominatedExchange
import Definitions.hex_8c.hex_d8.Def_WeilConjectures_PoincareDuality_TraceFKRefinementNormalizedIndependence
import Theorems.hex_ef.hex_79.Thm_WeilConjectures_CurveTrace_ConstantBaseChange_bcMap_const
import Theorems.hex_86.hex_fe.Thm_WeilConjectures_PoincareDuality_TraceFK_normalizedRelativePull_augmentation
import Theorems.hex_c9.hex_1a.Thm_WeilConjectures_PoincareDuality_TraceFK_shriekCounit_mono
import Theorems.hex_84.hex_e7.Thm_WeilConjectures_Etale_shriekCompIso_id_left
import Definitions.hex_3c.hex_0e.Def_AlgebraicCurve_Correspondence
import Definitions.hex_23.hex_e2.Def_AlgebraicCurve_FunctionFieldWeilPairingDivisorial
import Definitions.hex_9e.hex_0b.Def_ModularCurve_CanonicalDivisor

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.dominatedExchange_const`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite FiniteFields.Etale
open WeilConjectures.Etale
namespace WeilConjectures.CurveTrace.ParallelComponents.Pasting
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

local notation "adj" => smallEtalePullbackPushforwardAdjunction

theorem unit_pullId {X : Scheme.{0}} (F : SmallEtaleAbelianSheaf X) :
    (adj (𝟙 X)).unit.app F ≫ (smallEtalePushforward (𝟙 X)).map ((smallEtalePullbackId X).hom.app F) =
      (smallEtalePushforwardId X).inv.app F := by
  have k := unit_conjugateEquiv Adjunction.id (adj (𝟙 X)) (smallEtalePullbackId X).hom F
  have e : conjugateEquiv Adjunction.id (adj (𝟙 X)) (smallEtalePullbackId X).hom =
      (smallEtalePushforwardId X).inv :=
    Adjunction.conjugateEquiv_leftAdjointIdIso_hom _ _
  rw [e] at k
  simpa using k.symm

end WeilConjectures.CurveTrace.ParallelComponents.Pasting
end

end

section

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits Abelian AlgebraicGeometry FiniteFields.Etale HomologicalComplex
open WeilConjectures.Etale WeilConjectures.CurveTrace

namespace WeilConjectures.CurveTrace.Godement
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale WeilConjectures.Etale.hasDerivedCategoryAb

variable {Y : Scheme.{0}} (F : SmallEtaleAbelianSheaf Y)

theorem constIso_id_eq (B : Ab.{1}) : constIso (𝟙 Y) B = (smallEtalePullbackId Y).app (const Y B) := by
  ext1
  rw [constIso, smallEtalePullbackConstantIso_id]
  simp

end WeilConjectures.CurveTrace.Godement

open WeilConjectures.CurveTrace.ParallelComponents
open WeilConjectures.CurveTrace.ParallelComponents.Comparison
namespace WeilConjectures.CurveTrace.Twist
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000

variable {k : Type} [Field k] [Finite k] {X : Scheme.{0}}
  (c : X ⟶ Spec (.of k)) [IsProper c] (U : X.Opens)
  {L : SmallEtaleAbelianSheaf U.toScheme} {M : Type} [AddCommGroup M] [Finite M]
  (R : FiniteFrameCover L M) (n : ℕ) (p : ℕ) [Fact p.Prime] [CharP k p]

variable [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]

end WeilConjectures.CurveTrace.Twist
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat

namespace WeilConjectures.PoincareDuality.TraceFK

theorem constSupportAug_mono {U X : Scheme.{0}} (j : U ⟶ X) [IsOpenImmersion j] (A : Ab.{1}) :
    Mono (constSupportAug j A) := by
  have := shriekCounit_mono j (const X A)
  unfold constSupportAug
  infer_instance

end WeilConjectures.PoincareDuality.TraceFK
end

end

section

set_option autoImplicit false
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK
open WeilConjectures.CurveTrace.ParallelComponents.Pasting (restrCartesianPushforwardIso)
open WeilConjectures.CurveTrace.ConstantBaseChange (can bcMap_const)

local notation "PB" => smallEtalePullback
local notation "PF" => smallEtalePushforward

namespace WeilConjectures.Etale

private theorem rtf_E {𝒳 𝒲 𝒬 : Type*} [Category* 𝒳] [Category* 𝒲] [Category* 𝒬]
    (K! : 𝒳 ⥤ 𝒬) (Kr : 𝒬 ⥤ 𝒳) (ε : Kr ⋙ K! ⟶ 𝟭 𝒬) (Pa : 𝒲 ⥤ 𝒬) (U! : 𝒳 ⥤ 𝒲) (Ur : 𝒲 ⥤ 𝒳)
    (η : 𝟭 𝒳 ⟶ U! ⋙ Ur) (P1 : 𝒳 ⥤ 𝒳) (βinv : Ur ⋙ P1 ⟶ Pa ⋙ Kr) (pidinv : 𝟭 𝒳 ⟶ P1)
    {F F₁ R₀ : 𝒳} {V G : 𝒲}
    (sidinv : F ⟶ F₁) (zinv : P1.obj F₁ ⟶ R₀) (z : R₀ ⟶ P1.obj F₁) (scinv : U!.obj F₁ ⟶ V)
    (eq : V ⟶ U!.obj F) (g : U!.obj F ⟶ G) (θ : K!.obj R₀ ⟶ Pa.obj V) (ρ : R₀ ⟶ Kr.obj (Pa.obj V))
    (x : K!.obj F ⟶ Pa.obj (U!.obj F)) (hz : zinv ≫ z = 𝟙 _)
    (hθ : θ = K!.map ρ ≫ ε.app (Pa.obj V))
    (hρ : ρ = z ≫ P1.map (η.app F₁) ≫ P1.map (Ur.map scinv) ≫ βinv.app V)
    (hx : x = K!.map (sidinv ≫ pidinv.app F₁ ≫ zinv) ≫ θ ≫ Pa.map eq)
    (hsc : U!.map sidinv ≫ scinv ≫ eq = 𝟙 _) :
    x ≫ Pa.map g =
      K!.map (pidinv.app F ≫ P1.map (η.app F ≫ Ur.map g) ≫ βinv.app G) ≫ ε.app (Pa.obj G) := by
  subst hx hθ hρ
  have nε := ε.naturality (Pa.map (eq ≫ g))
  have nβ := βinv.naturality (eq ≫ g)
  have np := pidinv.naturality sidinv
  have nη := η.naturality sidinv
  simp only [Functor.comp_map, Functor.id_map, Functor.comp_obj, Functor.id_obj] at nε nβ np nη
  have h4 : U!.map sidinv ≫ scinv ≫ eq ≫ g = g := by
    have := congrArg (· ≫ g) hsc
    simpa only [Category.assoc, Category.id_comp] using this
  have inner : sidinv ≫ η.app F₁ ≫ Ur.map scinv ≫ Ur.map (eq ≫ g) = η.app F ≫ Ur.map g := by
    rw [reassoc_of% nη, ← Ur.map_comp, ← Ur.map_comp, h4]
  have key : (sidinv ≫ pidinv.app F₁ ≫ zinv) ≫ (z ≫ P1.map (η.app F₁) ≫ P1.map (Ur.map scinv) ≫ βinv.app V) ≫
      Kr.map (Pa.map (eq ≫ g)) = pidinv.app F ≫ P1.map (η.app F ≫ Ur.map g) ≫ βinv.app G := by
    simp only [Category.assoc]
    rw [reassoc_of% hz, ← nβ, reassoc_of% np, ← inner]
    simp only [Functor.map_comp, Category.assoc]
  rw [← key]
  simp only [Functor.map_comp, Category.assoc] at nε ⊢
  rw [nε]

private theorem rtf_tri {𝒞 𝒟 : Type*} [Category* 𝒞] [Category* 𝒟] {L : 𝒞 ⥤ 𝒟} {R : 𝒟 ⥤ 𝒞} (adj : L ⊣ R)
    {F : 𝒞} {G : 𝒟} (c : F ⟶ R.obj G) :
    adj.unit.app F ≫ R.map (L.map c ≫ adj.counit.app G) = c := by
  simp

private theorem rtf_A {𝒞 𝒟 : Type*} [Category* 𝒞] [Category* 𝒟] {L : 𝒟 ⥤ 𝒞} {R : 𝒞 ⥤ 𝒟} (adj : L ⊣ R)
    {M N : 𝒟} {T T' : 𝒞} (f : M ⟶ N) (c : L.obj N ⟶ T) (p : L.obj M ⟶ T') (t : T' ⟶ T)
    (h : p ≫ t = L.map f ≫ c) :
    (adj.unit.app M ≫ R.map p) ≫ R.map t = f ≫ adj.unit.app N ≫ R.map c := by
  rw [Category.assoc, ← R.map_comp, h, R.map_comp]
  have n := adj.unit.naturality f
  simp only [Functor.id_map, Functor.comp_map] at n
  rw [← Category.assoc, ← n, Category.assoc]

private theorem rtf_5 {𝒳 𝒲 𝒬 : Type*} [Category* 𝒳] [Category* 𝒲] [Category* 𝒬] (P1 : 𝒳 ⥤ 𝒳)
    (Pa : 𝒲 ⥤ 𝒬) (Kr PBk : 𝒬 ⥤ 𝒳) (Ur PBu : 𝒲 ⥤ 𝒳) (β : Pa ⋙ Kr ≅ Ur ⋙ P1) (rk : Kr ≅ PBk)
    (ru : Ur ≅ PBu) (bc : Pa ⋙ PBk ⟶ PBu ⋙ P1) {AX : 𝒳} {AW : 𝒲} {AQ : 𝒬} (cu : PBu.obj AW ≅ AX)
    (ck : PBk.obj AQ ≅ AX) (cn : AQ ⟶ Pa.obj AW) (pidinv cn1 : AX ⟶ P1.obj AX)
    (hb : β.hom.app AW ≫ P1.map (ru.hom.app AW) = rk.hom.app (Pa.obj AW) ≫ bc.app AW)
    (hbc : PBk.map cn ≫ bc.app AW ≫ P1.map cu.hom = ck.hom ≫ cn1) (hcan : cn1 = pidinv) :
    pidinv ≫ P1.map (cu.inv ≫ ru.inv.app AW) ≫ β.inv.app AW = (ck.inv ≫ rk.inv.app AQ) ≫ Kr.map cn := by
  subst hcan
  have nr := rk.inv.naturality cn
  have e1 : PBk.map cn ≫ bc.app AW = ck.hom ≫ cn1 ≫ P1.map cu.inv := by
    have h := congrArg (· ≫ P1.map cu.inv) hbc
    simp only [Category.assoc, ← P1.map_comp, cu.hom_inv_id, P1.map_id] at h
    erw [Category.comp_id] at h
    exact h
  have hR : rk.inv.app AQ ≫ Kr.map cn ≫ β.hom.app AW ≫ P1.map (ru.hom.app AW) = PBk.map cn ≫ bc.app AW := by
    rw [hb, ← Category.assoc, ← nr, Category.assoc]
    erw [Iso.inv_hom_id_app_assoc]
  have hL : P1.map (cu.inv ≫ ru.inv.app AW) ≫ P1.map (ru.hom.app AW) = P1.map cu.inv := by
    rw [← P1.map_comp, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  rw [← cancel_mono (β.hom.app AW), ← cancel_mono (P1.map (ru.hom.app AW))]
  simp only [Category.assoc]
  erw [Iso.inv_hom_id_app_assoc]
  rw [hL, hR, e1, Iso.inv_hom_id_assoc]

private theorem rtf_fin {𝒳 𝒬 : Type*} [Category* 𝒳] [Category* 𝒬] (K! : 𝒳 ⥤ 𝒬) (Kr : 𝒬 ⥤ 𝒳)
    (ε : Kr ⋙ K! ⟶ 𝟭 𝒬) {AX : 𝒳} {AQ N : 𝒬} (ck : AX ⟶ Kr.obj AQ) (cn : AQ ⟶ N) :
    K!.map (ck ≫ Kr.map cn) ≫ ε.app N = (K!.map ck ≫ ε.app AQ) ≫ cn := by
  have n := ε.naturality cn
  simp only [Functor.comp_map, Functor.id_map] at n
  rw [K!.map_comp, Category.assoc, n, Category.assoc]

private theorem rtf_theta {X W Q : Scheme.{0}} (u : X ⟶ W) [IsOpenImmersion u] (a : W ⟶ Q)
    (k : X ⟶ Q) [IsOpenImmersion k] (H : IsPullback u (𝟙 X) a k) (F : SmallEtaleAbelianSheaf X) :
    (sq10Exchange (𝟙 X) u (𝟙 X) a k H).app F =
      (shriek k).map ((sq10Restrict (𝟙 X) u (𝟙 X) a k H).hom.app F) ≫
        (shriekAdj k).counit.app ((PF a).obj ((shriek (𝟙 X ≫ u)).obj F)) := by
  simp [sq10Exchange]

private theorem rtf_rho {X W Q : Scheme.{0}} (u : X ⟶ W) [IsOpenImmersion u] (a : W ⟶ Q)
    (k : X ⟶ Q) [IsOpenImmersion k] (H : IsPullback u (𝟙 X) a k) (F : SmallEtaleAbelianSheaf X) :
    (sq10Restrict (𝟙 X) u (𝟙 X) a k H).hom.app F =
      (higherDirectImageZeroIso (𝟙 X)).hom.app ((shriek (𝟙 X)).obj F) ≫
        (PF (𝟙 X)).map ((shriekAdj u).unit.app ((shriek (𝟙 X)).obj F)) ≫
        (PF (𝟙 X)).map ((restr u).map ((shriekCompIso (𝟙 X) u).inv.app F)) ≫
        (restrCartesianPushforwardIso k a (𝟙 X) u H.flip).inv.app ((shriek (𝟙 X ≫ u)).obj F) := by
  simp [sq10Restrict]

private theorem rtf_sc {X W : Scheme.{0}} (u : X ⟶ W) [IsOpenImmersion u] (F : SmallEtaleAbelianSheaf X) :
    (shriek u).map ((shriekIdIso X).inv.app F) ≫ (shriekCompIso (𝟙 X) u).inv.app F ≫
      eqToHom (shriek_obj_congr (Category.id_comp u) F) = 𝟙 _ := by
  have h := congrArg (fun α => α.app F) (shriekCompIso_id_left u)
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.leftUnitor_hom_app, eqToHom_app,
    Category.comp_id] at h
  have e : eqToHom (shriek_obj_congr (Category.id_comp u) F) =
      (shriekCompIso (𝟙 X) u).hom.app F ≫ (shriek u).map ((shriekIdIso X).hom.app F) := h.symm
  rw [e, Iso.inv_hom_id_app_assoc, ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id]

set_option backward.isDefEq.respectTransparency.types false in

private theorem rtf_exchange {X W Q : Scheme.{0}} (u : X ⟶ W) [IsOpenImmersion u] (a : W ⟶ Q)
    (k : X ⟶ Q) [IsOpenImmersion k] (H : IsPullback u (𝟙 X) a k) (F : SmallEtaleAbelianSheaf X)
    {G : SmallEtaleAbelianSheaf W} (g : (shriek u).obj F ⟶ G) :
    dominatedExchange u a k H F ≫ (PF a).map g =
      (shriek k).map ((smallEtalePushforwardId X).inv.app F ≫
        (PF (𝟙 X)).map ((shriekAdj u).unit.app F ≫ (restr u).map g) ≫
        (restrCartesianPushforwardIso k a (𝟙 X) u H.flip).inv.app G) ≫
      (shriekAdj k).counit.app ((PF a).obj G) :=
  rtf_E (shriek k) (restr k) (shriekAdj k).counit (PF a) (shriek u) (restr u) (shriekAdj u).unit (PF (𝟙 X))
    (restrCartesianPushforwardIso k a (𝟙 X) u H.flip).inv (smallEtalePushforwardId X).inv
    ((shriekIdIso X).inv.app F) ((higherDirectImageZeroIso (𝟙 X)).inv.app ((shriek (𝟙 X)).obj F))
    ((higherDirectImageZeroIso (𝟙 X)).hom.app ((shriek (𝟙 X)).obj F)) ((shriekCompIso (𝟙 X) u).inv.app F)
    (eqToHom (shriek_obj_congr (Category.id_comp u) F)) g _ _ _
    (Iso.inv_hom_id_app (higherDirectImageZeroIso (𝟙 X)) ((shriek (𝟙 X)).obj F))
    (rtf_theta u a k H F) (rtf_rho u a k H F) rfl (rtf_sc u F)

private theorem rtf_can_id (X : Scheme.{0}) (A : Ab.{1}) :
    can (𝟙 X) A = (smallEtalePushforwardId X).inv.app (const X A) := by
  have h := WeilConjectures.CurveTrace.ParallelComponents.Pasting.unit_pullId (const X A)
  rw [can, WeilConjectures.CurveTrace.Godement.constIso_id_eq]
  exact h

set_option backward.isDefEq.respectTransparency.types false in

/-- On constant coefficients, the exchange of the dominated square is the normalized refinement map -/
theorem _root_.solution {X W Q : Scheme.{0}} (u : X ⟶ W) [IsOpenImmersion u] (a : W ⟶ Q)
    (k : X ⟶ Q) [IsOpenImmersion k] (H : IsPullback u (𝟙 X) a k) (A : Ab.{1}) :
    dominatedExchange u a k H (const X A) = normalizedRefinementSupportMap u k H.flip A := by
  haveI := constSupportAug_mono u A
  haveI : Mono ((PF a).map (constSupportAug u A)) := by
    haveI := (smallEtalePullbackPushforwardAdjunction a).rightAdjoint_preservesLimits
    infer_instance
  rw [← cancel_mono ((PF a).map (constSupportAug u A))]
  have hE := rtf_exchange u a k H (const X A) (constSupportAug u A)
  have h3 : (shriekAdj u).unit.app (const X A) ≫ (restr u).map (constSupportAug u A) =
      (constIso u A).inv ≫ (restrIsoPullback u).inv.app (const W A) :=
    rtf_tri (shriekAdj u) _
  have h5 := rtf_5 (PF (𝟙 X)) (PF a) (restr k) (PB k) (restr u) (PB u)
    (restrCartesianPushforwardIso k a (𝟙 X) u H.flip) (restrIsoPullback k) (restrIsoPullback u)
    (bcMap H) (constIso u A) (constIso k A) (can a A) ((smallEtalePushforwardId X).inv.app (const X A))
    (can (𝟙 X) A)
    (restrCartesianPushforward_eq_bcMap k a (𝟙 X) u H.flip (const W A))
    (bcMap_const H A) (rtf_can_id X A)
  have hA : normalizedRefinementSupportMap u k H.flip A ≫ (PF a).map (constSupportAug u A) =
      constSupportAug k A ≫ can a A :=
    rtf_A (smallEtalePullbackPushforwardAdjunction a) _ _ _ _
      (normalizedRelativePull_augmentation u k H.flip (𝟙 Q) A)
  rw [hE, h3, h5, hA]
  exact rtf_fin (shriek k) (restr k) (shriekAdj k).counit _ _

end WeilConjectures.Etale
end

end
