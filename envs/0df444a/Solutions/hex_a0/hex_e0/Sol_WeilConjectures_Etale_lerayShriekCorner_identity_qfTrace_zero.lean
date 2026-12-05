-- Prove2me | solution 1 for WeilConjectures.Etale.lerayShriekCorner_identity_qfTrace_zero
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T08:24:02.255891+00:00
-- url     : https://prove2.me/submissions/849a0d2d-9c8f-430f-ad9b-759ea6d56284

import Mathlib
import Theorems.hex_26.hex_58.Thm_WeilConjectures_Etale_lerayNativeLevelsNatIso_eq_shriekCorner
import Theorems.hex_f1.hex_48.Thm_WeilConjectures_Etale_lerayNative_qfTraceConst_clopen_var
import Theorems.hex_22.hex_0b.Thm_WeilConjectures_Etale_qfTraceConst_clopen_finiteFlat

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.lerayShriekCorner_identity_qfTrace_zero`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option Elab.async false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

local notation "PF" => smallEtalePushforward
local notation "PC" => smallEtalePushforwardComp
local notation "Sp" => DerivedCategory.Plus.singleFunctor

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

set_option backward.isDefEq.respectTransparency.types false

private theorem ci_unit_trace {X Y : Scheme.{0}} (g : X ⟶ Y) [IsIso g] (F : SmallEtaleAbelianSheaf Y) :
    (smallEtalePullbackPushforwardAdjunction g).unit.app F ≫ (finiteFlatTrace g).hom.app F = 𝟙 F := by
  have h := (finiteFlatTrace g).rank 1 (fun y => congrFun (Scheme.Hom.finrank_eq_one_of_isIso g) y) F
  rw [h, one_smul]

private def ci_pushEquiv {X Y : Scheme.{0}} (g : X ⟶ Y) [IsIso g] :
    SmallEtaleAbelianSheaf X ≌ SmallEtaleAbelianSheaf Y :=
  CategoryTheory.Equivalence.mk (PF g) (PF (inv g))
    ((smallEtalePushforwardId X).symm ≪≫ eqToIso (congrArg PF (IsIso.hom_inv_id g)).symm ≪≫ (PC g (inv g)).symm)
    (PC (inv g) g ≪≫ eqToIso (congrArg PF (IsIso.inv_hom_id g)) ≪≫ smallEtalePushforwardId Y)

private theorem ci_trace_isIso {X Y : Scheme.{0}} (g : X ⟶ Y) [IsIso g] (F : SmallEtaleAbelianSheaf Y) :
    IsIso ((finiteFlatTrace g).hom.app F) := by
  have : (PF g).IsEquivalence := (ci_pushEquiv g).isEquivalence_functor
  have : IsIso ((smallEtalePullbackPushforwardAdjunction g).unit.app F) :=
    (smallEtalePullbackPushforwardAdjunction g).isIso_unit_app_iff_mem_essImage.2
      (Functor.EssSurj.mem_essImage _ F)
  have h := ci_unit_trace g F
  have h' : (finiteFlatTrace g).hom.app F =
      inv ((smallEtalePullbackPushforwardAdjunction g).unit.app F) := by
    rw [← cancel_epi ((smallEtalePullbackPushforwardAdjunction g).unit.app F), h, IsIso.hom_inv_id]; rfl
  rw [h']
  infer_instance

private theorem app_eqToHom {C D : Type*} [Category* C] [Category* D] {F G : C ⥤ D} (θ : F ⟶ G) {X X' : C}
    (h : X = X') : θ.app X = eqToHom (congrArg F.obj h) ≫ θ.app X' ≫ eqToHom (congrArg G.obj h.symm) := by
  subst h
  simp

set_option backward.isDefEq.respectTransparency.types false in

private theorem zconv (ℓ : ℕ) [Fact ℓ.Prime] {U P Y : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j]
    [IsClosedImmersion j] (p : P ⟶ Y) [IsFinite p] [Flat (j ≫ p)] [LocallyOfFinitePresentation (j ≫ p)] (ν : ℕ) :
    ((qfTraceConst (openFiniteModel j p)).app ((CurveTr.Lseq ℓ).obj ν) :
        (RfShriek.higher j p (2 * 0)).obj ((CurveTr.Dsh ℓ U).obj ν) ⟶ (CurveTr.Dsh ℓ Y).obj ν) =
      qfTraceLevelZero ℓ j p (2 * 0) rfl ν := by
  rw [qfTraceConst_clopen_finiteFlat j p, qfTraceLevelZero, openFiniteModelZeroIso, Iso.trans_hom, NatTrans.comp_app,
    eqToIso.hom, app_eqToHom (openFiniteModelHigherZeroIso j p).hom
      (rfl : const U ((CurveTr.Lseq ℓ).obj ν) = (CurveTr.Dsh ℓ U).obj ν)]
  simp only [eqToHom_app, Category.assoc]
  rfl

private theorem z_sig' {X : Scheme.{0}} (ℓ : ℕ) [Fact ℓ.Prime] (ν : ℕ) :
    IsIso (qfTraceLevelZero ℓ (𝟙 X) (𝟙 X) (2 * 0) rfl ν) := by
  have := ci_trace_isIso (𝟙 X ≫ 𝟙 X) (const X ((CurveTr.Lseq ℓ).obj ν))
  unfold qfTraceLevelZero
  infer_instance

private theorem ciz_qfopen {X Y : Scheme.{0}} {f : X ⟶ Y} [Flat f] [LocallyOfFinitePresentation f]
    (c : Model f) [IsFinite c.p] [Flat (c.j ≫ c.p)] [LocallyOfFinitePresentation (c.j ≫ c.p)] :
    qfTraceConst c = qfTraceConst (openFiniteModel c.j c.p) := by
  obtain ⟨P, j, p, _, _, rfl⟩ := c
  rfl

private theorem ciz_abs {𝒞 : Type*} [Category* 𝒞] {A M C : 𝒞} (g₁ : A ⟶ M) (g₂ : M ⟶ A) (σ : A ⟶ C)
    (hσ : IsIso σ) (h : g₁ ≫ g₂ ≫ σ = σ) : g₁ ≫ g₂ = 𝟙 A := by
  rw [← cancel_mono σ, Category.assoc, h, Category.id_comp]

set_option backward.isDefEq.respectTransparency.types false in

/-- Degree-zero reading of the Leray corner for a finite model of the identity -/
theorem _root_.solution {K : Type} [Field K] [PerfectField K] (ℓ : ℕ) [Fact ℓ.Prime] {X : Scheme.{0}}
    (w : X ⟶ Spec (.of K)) [LocallyOfFiniteType (𝟙 X ≫ w)]
    {u : X ⟶ X} [Flat u] [LocallyOfFinitePresentation u] (m : Model u) [IsFinite m.p]
    [IsClosedImmersion m.j] [Flat (m.j ≫ m.p)] [LocallyOfFinitePresentation (m.j ≫ m.p)]
    [TopologicalSpace.NoetherianSpace X] [IsLocallyNoetherian X]
    (hId : LocallyProjective K (𝟙 X)) (hm : LocallyProjective K m.p)
    (h : 𝟙 X ≫ 𝟙 X = ((m.j ≫ m.p) ≫ 𝟙 X) ≫ 𝟙 X)
    (hd : ∀ s : X, topologicalKrullDim ↥((𝟙 X ≫ 𝟙 X).base ⁻¹' {s}) ≤ (0 : ℕ))
    (he : ∀ s : X, topologicalKrullDim ↥((m.j ≫ m.p).base ⁻¹' {s}) ≤ (0 : ℕ))
    (hS : IsUnit (ℓ : Γ(X, ⊤)))
    [∀ x, ((lerayShriekAb m.j m.p).obj ((CurveTr.Dsh ℓ X ⋙ Sp _ 0).obj x)).IsLE ((2 * 0 : ℕ) : ℤ)] (ν : ℕ) :
    (lerayShriekCorner w (𝟙 X) (𝟙 X) (𝟙 X) (𝟙 X) m.j m.p hId hId hm h 0 0 ℓ hd hS (CurveTr.Dsh ℓ X)
        (constantLevelComplex_isLevel ℓ X) (fun x b => constantLevelShriek_isPrimary ℓ m.j m.p x b)).hom.app ν ≫
      (RfShriek.higher (𝟙 X) (𝟙 X) (2 * 0)).map (X := (RfShriek.higher m.j m.p (2 * 0)).obj ((CurveTr.Dsh ℓ X).obj ν))
        (Y := (CurveTr.Dsh ℓ X).obj ν) ((qfTraceConst m).app ((CurveTr.Lseq ℓ).obj ν)) = 𝟙 _ := by
  have hrk : LocallyProjective K (m.p ≫ 𝟙 X) := by simpa using hm
  have hp₀ : LocallyProjective K ((m.p ≫ 𝟙 X) ≫ 𝟙 X) := by simpa using hm
  have hz := lerayNative_qfTraceConst_clopen_var ℓ w (𝟙 X) (𝟙 X) (𝟙 X) (𝟙 X) m hId hId hm hrk hp₀ h hd he hS hS ν
  rw [← lerayNativeLevelsNatIso_eq_shriekCorner w (𝟙 X) (𝟙 X) (𝟙 X) (𝟙 X) m.j m.p hId hId hm h 0 0 ℓ hd he hS hS]

  rw [show qfTraceLevelZero ℓ (𝟙 X) (𝟙 X) (2 * (0 + 0)) rfl ν = qfTraceLevelZero ℓ (𝟙 X) (𝟙 X) (2 * 0) rfl ν from rfl] at hz
  rw [ciz_qfopen m, zconv ℓ m.j m.p ν]
  exact ciz_abs _ _ _ (z_sig' ℓ ν) hz

end WeilConjectures.Etale
end

end
