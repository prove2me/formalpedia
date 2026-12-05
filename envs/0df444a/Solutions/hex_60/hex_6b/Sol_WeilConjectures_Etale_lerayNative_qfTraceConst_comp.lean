-- Prove2me | solution 1 for WeilConjectures.Etale.lerayNative_qfTraceConst_comp
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T08:07:20.218791+00:00
-- url     : https://prove2.me/submissions/67436e4e-d670-427f-bab2-0264bb46dcd7

import Mathlib
import Definitions.hex_f3.hex_af.Def_WeilConjectures_PoincareDuality_TraceFKFiniteLerayTruncationZeroHeavy
import Theorems.hex_29.hex_91.Thm_WeilConjectures_Etale_lerayNative_qfTraceConst_clopen
import Theorems.hex_8d.hex_c9.Thm_WeilConjectures_Etale_lerayNative_qfTraceConst_comp_of_points
import Theorems.hex_d4.hex_85.Thm_WeilConjectures_Etale_locallyProjective_of_finite_over_field
import Theorems.hex_cd.hex_51.Thm_WeilConjectures_Etale_locallyProjective_of_finite_spec
import Theorems.hex_22.hex_0b.Thm_WeilConjectures_Etale_qfTraceConst_clopen_finiteFlat

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.lerayNative_qfTraceConst_comp`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.PoincareDuality.TraceFK

theorem isClosedImmersion_open_of_finite_point {K : Type} [Field K]
    {U P : Scheme.{0}} (j : U ⟶ P) (p : P ⟶ Spec (.of K))
    [IsOpenImmersion j] [IsFinite p] : IsClosedImmersion j := by
  let s : Spec (.of K) := ⟨⊥, Ideal.isPrime_bot⟩
  have : Subsingleton (Spec (.of K)) := inferInstanceAs (Subsingleton (PrimeSpectrum K))
  have hs : p.base ⁻¹' {s} = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    exact Set.mem_singleton_iff.mpr (Subsingleton.elim (p x) s)
  have h := p.isDiscrete_preimage_singleton s
  rw [hs] at h
  have : DiscreteTopology P := isDiscrete_univ_iff.mp h
  exact IsClosedImmersion.of_isPreimmersion j (isClosed_discrete _)

end WeilConjectures.PoincareDuality.TraceFK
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

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

set_option backward.isDefEq.respectTransparency.types false in

private theorem qfTraceConst_eq_open {X Y : Scheme.{0}} {f : X ⟶ Y} [Flat f] [LocallyOfFinitePresentation f]
    (c : Model f) [IsFinite c.p] [Flat (c.j ≫ c.p)] [LocallyOfFinitePresentation (c.j ≫ c.p)] :
    qfTraceConst c = qfTraceConst (openFiniteModel c.j c.p) := by
  obtain ⟨P, j, p, _, _, rfl⟩ := c
  rfl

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

set_option backward.isDefEq.respectTransparency.types false in

private theorem zconv' (ℓ : ℕ) [Fact ℓ.Prime] {U P Y : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j]
    [IsClosedImmersion j] (p : P ⟶ Y) [IsFinite p] [Flat (j ≫ p)] [LocallyOfFinitePresentation (j ≫ p)] (ν : ℕ) :
    ((qfTraceConst (openFiniteModel j p)).app ((CurveTr.Lseq ℓ).obj ν) :
        (RfShriek.higher j p (2 * (0 + 0))).obj ((CurveTr.Dsh ℓ U).obj ν) ⟶ (CurveTr.Dsh ℓ Y).obj ν) =
      qfTraceLevelZero ℓ j p (2 * (0 + 0)) rfl ν := by
  rw [qfTraceConst_clopen_finiteFlat j p, qfTraceLevelZero, openFiniteModelZeroIso, Iso.trans_hom, NatTrans.comp_app,
    eqToIso.hom, app_eqToHom (openFiniteModelHigherZeroIso j p).hom
      (rfl : const U ((CurveTr.Lseq ℓ).obj ν) = (CurveTr.Dsh ℓ U).obj ν)]
  simp only [eqToHom_app, Category.assoc]
  rfl

set_option backward.isDefEq.respectTransparency.types false in

private theorem zconvM (ℓ : ℕ) [Fact ℓ.Prime] {X Y : Scheme.{0}} {f : X ⟶ Y} [Flat f] [LocallyOfFinitePresentation f]
    (c : Model f) [IsFinite c.p] [IsClosedImmersion c.j] [Flat (c.j ≫ c.p)] [LocallyOfFinitePresentation (c.j ≫ c.p)]
    (ν : ℕ) :
    ((qfTraceConst c).app ((CurveTr.Lseq ℓ).obj ν) :
        (RfShriek.higher c.j c.p (2 * 0)).obj ((CurveTr.Dsh ℓ X).obj ν) ⟶ (CurveTr.Dsh ℓ Y).obj ν) =
      qfTraceLevelZero ℓ c.j c.p (2 * 0) rfl ν := by
  rw [qfTraceConst_eq_open c]
  exact zconv ℓ c.j c.p ν

set_option backward.isDefEq.respectTransparency.types false in

private theorem zconvM' (ℓ : ℕ) [Fact ℓ.Prime] {X Y : Scheme.{0}} {f : X ⟶ Y} [Flat f] [LocallyOfFinitePresentation f]
    (c : Model f) [IsFinite c.p] [IsClosedImmersion c.j] [Flat (c.j ≫ c.p)] [LocallyOfFinitePresentation (c.j ≫ c.p)]
    (ν : ℕ) :
    ((qfTraceConst c).app ((CurveTr.Lseq ℓ).obj ν) :
        (RfShriek.higher c.j c.p (2 * (0 + 0))).obj ((CurveTr.Dsh ℓ X).obj ν) ⟶ (CurveTr.Dsh ℓ Y).obj ν) =
      qfTraceLevelZero ℓ c.j c.p (2 * (0 + 0)) rfl ν := by
  rw [qfTraceConst_eq_open c]
  exact zconv' ℓ c.j c.p ν

set_option backward.isDefEq.respectTransparency.types false in

/-- (Var 3) in degree zero: the degree-zero trace of a composite of quasi-finite flat maps -/
theorem _root_.solution {K : Type} [Field K] [IsAlgClosed K] (ℓ : ℕ) [Fact ℓ.Prime]
    {T : Scheme.{0}} (w : T ⟶ Spec (.of K)) [LocallyOfFiniteType w] [IsSeparated w] [IsLocallyNoetherian T]
    {X' X : Scheme.{0}}
    {b : X' ⟶ X} [Flat b] [LocallyOfFinitePresentation b] [LocallyQuasiFinite b]
    (m : Model b) [IsFinite m.p]
    {u : X ⟶ T} [Flat u] [LocallyOfFinitePresentation u] [LocallyQuasiFinite u]
    (a : Model u) [IsFinite a.p]
    {bu : X' ⟶ T} [Flat bu] [LocallyOfFinitePresentation bu] [LocallyQuasiFinite bu]
    (a' : Model bu) [IsFinite a'.p]
    [LocallyOfFiniteType (a'.p ≫ w)] [LocallyOfFiniteType (a.p ≫ w)]
    [TopologicalSpace.NoetherianSpace X'] [IsLocallyNoetherian X]
    (hp : LocallyProjective K a'.p) (hq : LocallyProjective K a.p) (hr : LocallyProjective K m.p)
    (h : a'.j ≫ a'.p = ((m.j ≫ m.p) ≫ a.j) ≫ a.p)
    (hd : ∀ s : T, topologicalKrullDim ↥((a.j ≫ a.p).base ⁻¹' {s}) ≤ (0 : ℕ))
    (he : ∀ y : X, topologicalKrullDim ↥((m.j ≫ m.p).base ⁻¹' {y}) ≤ (0 : ℕ))
    (hY : IsUnit (ℓ : Γ(X, ⊤))) (hS : IsUnit (ℓ : Γ(T, ⊤))) (ν : ℕ) :
    (lerayNativeLevelsNatIso w a'.j a'.p a.j a.p m.j m.p hp hq hr h 0 0 ℓ hd he hY hS).hom.app ν ≫
        (RfShriek.higher a.j a.p (2 * 0)).map
          ((qfTraceConst m).app ((CurveTr.Lseq ℓ).obj ν) :
            (RfShriek.higher m.j m.p (2 * 0)).obj ((CurveTr.Dsh ℓ X').obj ν) ⟶ (CurveTr.Dsh ℓ X).obj ν) ≫
        ((qfTraceConst a).app ((CurveTr.Lseq ℓ).obj ν) :
            (RfShriek.higher a.j a.p (2 * 0)).obj ((CurveTr.Dsh ℓ X).obj ν) ⟶ _) =
      ((qfTraceConst a').app ((CurveTr.Lseq ℓ).obj ν) :
          (RfShriek.higher a'.j a'.p (2 * (0 + 0))).obj ((CurveTr.Dsh ℓ X').obj ν) ⟶ _) := by
  refine lerayNative_qfTraceConst_comp_of_points ℓ w ?_ m a a' hp hq hr h hd he hY hS ν
  intro Xs' Xs bs _ _ _ ms _ us _ _ _ as _ bus _ _ _ a's _ _ _ _ _ hps hqs hrs hs hds hes hYs hSs νs
  have : Flat (ms.j ≫ ms.p) := by rw [ms.fac]; infer_instance
  have : LocallyOfFinitePresentation (ms.j ≫ ms.p) := by rw [ms.fac]; infer_instance
  have : Flat (as.j ≫ as.p) := by rw [as.fac]; infer_instance
  have : LocallyOfFinitePresentation (as.j ≫ as.p) := by rw [as.fac]; infer_instance
  have : Flat (a's.j ≫ a's.p) := by rw [a's.fac]; infer_instance
  have : LocallyOfFinitePresentation (a's.j ≫ a's.p) := by rw [a's.fac]; infer_instance
  haveI : IsClosedImmersion as.j := isClosedImmersion_open_of_finite_point as.j as.p
  haveI : IsClosedImmersion a's.j := isClosedImmersion_open_of_finite_point a's.j a's.p
  haveI : IsClosedImmersion ms.j := isClosedImmersion_open_of_finite_point ms.j (ms.p ≫ as.j ≫ as.p)
  have hrk : LocallyProjective K (ms.p ≫ as.j) := locallyProjective_of_finite_over_field K (ms.p ≫ as.j) as.p
  have hp₀ : LocallyProjective K ((ms.p ≫ as.j) ≫ as.p) :=
    locallyProjective_of_finite_spec K K ((ms.p ≫ as.j) ≫ as.p)
  haveI : ∀ x, ((lerayShriekAb ms.j ms.p).obj
      ((CurveTr.Dsh ℓ Xs' ⋙ DerivedCategory.Plus.singleFunctor _ 0).obj x)).IsLE ((2 * 0 : ℕ) : ℤ) := fun x =>
    WeilConjectures.PoincareDuality.TraceFK.finiteShriek_isLE ms.j ms.p ((CurveTr.Dsh ℓ Xs').obj x)
  have H := lerayNative_qfTraceConst_clopen ℓ (𝟙 _) a's.j a's.p as.j as.p ms.j ms.p hps hqs hrs hrk hp₀ hs hds hes hYs
    hSs νs

  rw [show @IsProper.instOfIsFinite _ _ a's.p ‹IsFinite a's.p› = a's.proper_p from rfl] at H
  rw [show @IsProper.instOfIsFinite _ _ as.p ‹IsFinite as.p› = as.proper_p from rfl] at H
  rw [show @IsProper.instOfIsFinite _ _ ms.p ‹IsFinite ms.p› = ms.proper_p from rfl] at H

  rw [zconvM ℓ ms νs, zconvM ℓ as νs, zconvM' ℓ a's νs]
  exact H
end WeilConjectures.Etale
end

end
