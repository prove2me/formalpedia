-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LocFn.exists_eigFrame_univ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:57:55.965343+00:00
-- url     : https://prove2.me/submissions/56d1d37f-ce13-4125-9c6a-6dc300e8ae35

import Mathlib
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_9c.hex_41.Def_Formalism_LocalToGlobal_ProjectiveLattices_VAtVNeBot
import Definitions.hex_e6.hex_74.Def_Formalism_LocalToGlobal_ProjectiveLattices_RulInst
import Definitions.hex_e3.hex_00.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StableEig
import Definitions.hex_b9.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StableEigenTangentsPullback
import Theorems.hex_75.hex_c8.Thm_GlobalTheory_CompanionTheory_Ar_LocFn_Transfer_tanEquiv_apply
import Theorems.hex_81.hex_12.Thm_GlobalTheory_CompanionTheory_Ar_LocFn_Transfer_isEigFrame_iff
import Theorems.hex_d2.hex_6a.Thm_GlobalTheory_CompanionTheory_Ar_LocFn_dualMap_eq_pj
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul


attribute [local simp] GlobalTheory.CompanionTheory.Ar.LocFn.Transfer.tanEquiv_apply

set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.LocFn
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LocFn
open Transfer
namespace GlobalTheory.CompanionTheory.Ar.LocFn
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F) (Y : Model Xo c β) (T : Type) [CommRing T] (y : Sp T ⟶ Xo.XF c) (A : Type) [CommRing A] (x₀ : Sp A ⟶ Y.X) (κ : c.F →+* A) (θ : A →+* T) (σ : E →+* ℂ) (r : ℕ) (e : Fin r → (epsAt x₀ ⟶ Y.t.G)), spMap θ ≫ x₀ = y ≫ Y.j → StableEig Y.t x₀ κ σ e → ∃ V : Fin r → (epsAt (under y) ⟶ Xo.univ.t.G), (∀ i, Tied Y y (V i).left (spMap (Formalism.L2.Pj.dualMap θ) ≫ (e i).left)) ∧ IsEigFrame Xo.univ.t.act (under y) ((θ.comp κ).comp (tauIn c σ)) V := by
  intro E _ _ _ H D l Xo c O _ β Y T _ y A _ x₀ κ θ σ r e hx hst
  have hq : IsGrpPullback Y.oF.t.G Y.t.G Y.j Y.m.φ := Y.m.cart
  have hp : IsGrpPullback Y.oF.t.G Xo.univ.t.G (pullback.fst _ _) Y.m0.toSABMap.φ := Y.m0.cart
  have hover : ∀ i, (spMap (GlobalTheory.CompanionTheory.Ar.dualMap θ) ≫ (e i).left) ≫ Y.t.G.hom =
      spMap (algebraMap T (DualNumber T)) ≫ y ≫ Y.j := fun i => by
    have h1 : (e i).left ≫ Y.t.G.hom = spMap (algebraMap A (DualNumber A)) ≫ x₀ := Over.w (e i)
    rw [Category.assoc, h1, ← hx, ← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
    have : (GlobalTheory.CompanionTheory.Ar.dualMap θ).comp (algebraMap A (DualNumber A)) = (algebraMap T (DualNumber T)).comp θ := by
      have hA : ∀ a : A, algebraMap A (DualNumber A) a = TrivSqZeroExt.inl a := fun _ => rfl
      have hT : ∀ a : T, algebraMap T (DualNumber T) a = TrivSqZeroExt.inl a := fun _ => rfl
      ext a <;> simp [GlobalTheory.CompanionTheory.Ar.dualMap, hA, hT]
    rw [this]
  let v : Fin r → (epsAt (y ≫ Y.j) ⟶ Y.t.G) := fun i => Over.homMk (spMap (GlobalTheory.CompanionTheory.Ar.dualMap θ) ≫ (e i).left) (hover i)
  have hv : IsEigFrame Y.t.act (y ≫ Y.j) ((θ.comp κ).comp (tauIn c σ)) v :=
    hst T θ (y ≫ Y.j) hx v (fun i => rfl)
  let w : Fin r → (epsAt y ⟶ Y.oF.t.G) := fun i => (tanMap_surjective hq y (v i)).choose
  have hw : ∀ i, tanMap hq y (w i) = v i := fun i => (tanMap_surjective hq y (v i)).choose_spec
  have hfr : IsEigFrame Y.oF.t.act y ((θ.comp κ).comp (tauIn c σ)) w := by
    refine (isEigFrame_iff hq Y.oF.t.act Y.t.act Y.m.act y _ w).1 ?_
    simpa only [hw] using hv
  refine ⟨fun i => tanMap hp y (w i), fun i => ⟨(w i).left, Over.w (w i), rfl, ?_⟩,
    (isEigFrame_iff hp Y.oF.t.act Xo.univ.t.act Y.m0.act y _ w).2 hfr⟩
  have := congrArg (fun z => z.left) (hw i)
  rw [dualMap_eq_pj]
  exact this
end GlobalTheory.CompanionTheory.Ar.LocFn
