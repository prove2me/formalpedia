-- Prove2me | solution 1 for WeilConjectures.Etale.lerayShriekCorner_outerIdentity_qfTrace
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T08:07:24.457896+00:00
-- url     : https://prove2.me/submissions/cf539a5e-6185-4f8e-9d7e-08d679ae90a8

import Mathlib
import Theorems.hex_b8.hex_da.Thm_WeilConjectures_Etale_lerayShriekCorner_outerIdentity_read
import Theorems.hex_22.hex_0b.Thm_WeilConjectures_Etale_qfTraceConst_clopen_finiteFlat

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.lerayShriekCorner_outerIdentity_qfTrace`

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

variable {k : Type}
  [Field k]
  [Finite k]
  {X : Scheme.{0}}
  (c : X ⟶ Spec (.of k))
  [IsProper c]
  (U : X.Opens)
  {M : Type}
  [AddCommGroup M]
  [Finite M]
  (p : ℕ)
  [Fact p.Prime]
  [CharP k p]

variable [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]

end WeilConjectures.CurveTrace.Twist
end

end

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK
open WeilConjectures.Etale.TraceFlat
open WeilConjectures.CurveTrace.ParallelComponents.Pasting (unit_pullId)
open WeilConjectures.CurveTrace.Godement (constIso_id_eq)

local notation "Sp" => DerivedCategory.Plus.singleFunctor
local notation "PF" => smallEtalePushforward

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

set_option backward.isDefEq.respectTransparency.types false

private theorem pco_trace {Y : Scheme.{0}} (f : Y ⟶ Y) [IsFinite f] [Flat f] [LocallyOfFinitePresentation f]
    (hf : f = 𝟙 Y) (N : Ab.{1}) :
    (PF f).map (constIso f N).inv ≫ (finiteFlatTrace f).hom.app (const Y N) =
      eqToHom (congrArg (fun g => (PF g).obj (const Y N)) hf) ≫ (smallEtalePushforwardId Y).hom.app (const Y N) := by
  subst hf
  have hrk := (finiteFlatTrace (𝟙 Y)).rank 1
    (fun y => congrFun (Scheme.Hom.finrank_eq_one_of_isIso (𝟙 Y)) y) (const Y N)
  rw [one_smul] at hrk
  rw [eqToHom_refl, Category.id_comp, ← cancel_epi ((smallEtalePushforwardId Y).inv.app (const Y N)),
    Iso.inv_hom_id_app, constIso_id_eq, ← unit_pullId]
  simp only [Category.assoc, Iso.app_inv]
  rw [← Functor.map_comp_assoc, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id, Category.id_comp, hrk]
  rfl

private theorem pco_sig_core {Y P : Scheme.{0}} (j : Y ⟶ P) [IsOpenImmersion j] [IsClosedImmersion j] (p : P ⟶ Y)
    [IsFinite p] [IsFinite (j ≫ p)] [Flat (j ≫ p)] [LocallyOfFinitePresentation (j ≫ p)] (hu : j ≫ p = 𝟙 Y)
    (N : Ab.{1}) :
    (qfTraceConst (openFiniteModel j p)).app N =
      (openFiniteModelHigherZeroIso j p).hom.app (const Y N) ≫
        eqToHom (congrArg (fun g => (PF g).obj (const Y N)) hu) ≫
        (smallEtalePushforwardId Y).hom.app (const Y N) := by
  rw [qfTraceConst_clopen_finiteFlat j p N, pco_trace (j ≫ p) hu N]

private theorem pco_qfopen {X Y : Scheme.{0}} {f : X ⟶ Y} [Flat f] [LocallyOfFinitePresentation f]
    (c : Model f) [IsFinite c.p] [Flat (c.j ≫ c.p)] [LocallyOfFinitePresentation (c.j ≫ c.p)] :
    qfTraceConst c = qfTraceConst (openFiniteModel c.j c.p) := by
  obtain ⟨P, j, p, _, _, rfl⟩ := c
  dsimp only

private theorem pco_sig {Y : Scheme.{0}} {u : Y ⟶ Y} [Flat u] [LocallyOfFinitePresentation u] (hu : u = 𝟙 Y)
    (m : Model u) [IsFinite m.p] [IsClosedImmersion m.j] (N : Ab.{1}) :
    ((qfTraceConst m).app N : (RfShriek.higher m.j m.p (2 * 0)).obj ((Const Y).obj N) ⟶ (Const Y).obj N) =
      (openFiniteModelHigherZeroIso m.j m.p).hom.app ((Const Y).obj N) ≫
        eqToHom (congrArg (fun g => (PF g).obj (const Y N)) (m.fac.trans hu)) ≫
        (smallEtalePushforwardId Y).hom.app (const Y N) := by
  haveI : Flat (m.j ≫ m.p) := by rw [m.fac]; infer_instance
  haveI : LocallyOfFinitePresentation (m.j ≫ m.p) := by rw [m.fac]; infer_instance
  haveI : IsFinite (m.j ≫ m.p) := by rw [m.fac, hu]; infer_instance
  rw [pco_qfopen m, pco_sig_core m.j m.p (m.fac.trans hu) N]

private theorem pco_tail {Y : Scheme.{0}} (f : Y ⟶ Y) (hf : f = 𝟙 Y) {A C : SmallEtaleAbelianSheaf Y} (φ : A ⟶ C) :
    (smallEtalePushforwardId Y).inv.app A ≫ eqToHom (congrArg (fun g => (PF g).obj A) hf.symm) ≫
      (PF f).map φ ≫ eqToHom (congrArg (fun g => (PF g).obj C) hf) ≫ (smallEtalePushforwardId Y).hom.app C = φ := by
  subst hf
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.id_comp,
    ← (smallEtalePushforwardId Y).inv.naturality_assoc, Iso.inv_hom_id_app]
  exact Category.comp_id _

private theorem oz_eq {U P Y : Scheme.{0}} (j : U ⟶ P) (p : P ⟶ Y) [IsOpenImmersion j] [IsClosedImmersion j]
    [IsFinite p] (A : SmallEtaleAbelianSheaf U) :
    (openFiniteModelZeroIso j p (2 * 0) rfl).hom.app A =
      ((openFiniteModelHigherZeroIso j p).hom.app A : (RfShriek.higher j p (2 * 0)).obj A ⟶ _) := by
  simp only [openFiniteModelZeroIso, Iso.trans_hom, NatTrans.comp_app, eqToIso.hom]
  exact Category.id_comp _

private theorem pco_abs {𝒞 : Type*} [Category* 𝒞] {S RA RC PA PC C : 𝒞} (E : S ⟶ RA) (Rφ : RA ⟶ RC)
    (θA : RA ⟶ PA) (θC : RC ⟶ PC) (Pφ : PA ⟶ PC) (rest : PC ⟶ C) (x : S ⟶ PA) (y : S ⟶ C)
    (hnat : Rφ ≫ θC = θA ≫ Pφ) (hE : E ≫ θA = x) (htail : x ≫ Pφ ≫ rest = y) :
    E ≫ Rφ ≫ θC ≫ rest = y := by
  rw [reassoc_of% hnat, reassoc_of% hE, htail]

set_option backward.isDefEq.respectTransparency.types false in

/-- Leray corner with a finite model of the identity as outer step, followed by its degree-zero trace -/
theorem _root_.solution {K : Type} [Field K] [PerfectField K] (ℓ : ℕ) [Fact ℓ.Prime]
    {X Y P : Scheme.{0}} (w : Y ⟶ Spec (.of K)) (i : X ⟶ P) [IsOpenImmersion i] (r : P ⟶ Y) [IsProper r]
    {u : Y ⟶ Y} [Flat u] [LocallyOfFinitePresentation u] (hu : u = 𝟙 Y) (m : Model u) [IsFinite m.p]
    [LocallyOfFiniteType (r ≫ w)] [LocallyOfFiniteType (m.p ≫ w)]
    [TopologicalSpace.NoetherianSpace X] [TopologicalSpace.NoetherianSpace Y] [IsLocallyNoetherian Y]
    (hr : LocallyProjective K r) (hm : LocallyProjective K m.p) (h : i ≫ r = ((i ≫ r) ≫ m.j) ≫ m.p) (e : ℕ)
    (hd : ∀ s : Y, topologicalKrullDim ↥((m.j ≫ m.p).base ⁻¹' {s}) ≤ (0 : ℕ)) (hS : IsUnit (ℓ : Γ(Y, ⊤)))
    [∀ x, ((lerayShriekAb i r).obj ((CurveTr.Dsh ℓ X ⋙ Sp _ 0).obj x)).IsLE ((2 * e : ℕ) : ℤ)]
    (ν : ℕ) (N : Ab.{1}) (φ : (RfShriek.higher i r (2 * e)).obj ((CurveTr.Dsh ℓ X).obj ν) ⟶ (Const Y).obj N) :
    (lerayShriekCorner w i r m.j m.p i r hr hm hr h 0 e ℓ hd hS (CurveTr.Dsh ℓ X)
        (constantLevelComplex_isLevel ℓ X) (fun x b => constantLevelShriek_isPrimary ℓ i r x b)).hom.app ν ≫
      (RfShriek.higher m.j m.p (2 * 0)).map φ ≫
      ((qfTraceConst m).app N : (RfShriek.higher m.j m.p (2 * 0)).obj ((Const Y).obj N) ⟶ (Const Y).obj N) =
    eqToHom (by rw [Nat.zero_add]; rfl) ≫ φ := by
  have hjp : m.j ≫ m.p = 𝟙 Y := m.fac.trans hu
  haveI : IsClosedImmersion (m.j ≫ m.p) := by rw [hjp]; infer_instance
  haveI : IsClosedImmersion m.j := IsClosedImmersion.of_comp m.j m.p
  rw [pco_sig hu m N]
  have hE := lerayShriekCorner_outerIdentity_read ℓ w i r hu m hr hm h e hd hS ν

  rw [oz_eq] at hE
  have hnat : ((RfShriek.higher m.j m.p (2 * 0)).map φ ≫
      ((openFiniteModelHigherZeroIso m.j m.p).hom.app ((Const Y).obj N) :
        (RfShriek.higher m.j m.p (2 * 0)).obj ((Const Y).obj N) ⟶ _)) =
      ((openFiniteModelHigherZeroIso m.j m.p).hom.app
          ((RfShriek.higher i r (2 * e)).obj ((CurveTr.Dsh ℓ X).obj ν)) :
          (RfShriek.higher m.j m.p (2 * 0)).obj ((RfShriek.higher i r (2 * e)).obj ((CurveTr.Dsh ℓ X).obj ν)) ⟶
            _) ≫ (PF (m.j ≫ m.p)).map φ :=
    (openFiniteModelHigherZeroIso m.j m.p).hom.naturality φ
  refine pco_abs _ _ _ _ _ _ _ _ hnat hE ?_
  simp only [Category.assoc]
  rw [pco_tail (m.j ≫ m.p) hjp φ]

end WeilConjectures.Etale
end

end
