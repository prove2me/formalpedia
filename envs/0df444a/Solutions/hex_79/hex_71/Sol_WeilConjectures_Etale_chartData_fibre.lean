-- Prove2me | solution 1 for WeilConjectures.Etale.chartData_fibre
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T02:38:59.794163+00:00
-- url     : https://prove2.me/submissions/57b0ae1b-58dd-486d-b762-1dcbfb2e16a3

import Mathlib
import Definitions.hex_3a.hex_20.Def_WeilConjectures_PoincareDuality_FundSuccProjective
import Definitions.hex_4b.hex_d8.Def_WeilConjectures_PoincareDuality_TraceFKQfTrace
import Theorems.hex_93.hex_46.Thm_WeilConjectures_TraceFormula_Glue_locallyProjective_pullback_snd_point
import Theorems.hex_b0.hex_12.Thm_WeilConjectures_Etale_P1_baseChange_isPullback
import Definitions.hex_3c.hex_0e.Def_AlgebraicCurve_Correspondence
import Definitions.hex_23.hex_e2.Def_AlgebraicCurve_FunctionFieldWeilPairingDivisorial
import Definitions.hex_9e.hex_0b.Def_ModularCurve_CanonicalDivisor
import Definitions.hex_09.hex_ff.Def_FiniteFields_BettiNumbers

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.chartData_fibre`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
set_option Elab.async false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.TraceFormula.Glue

open WeilConjectures.CurveTrace
open CoefficientComplex

set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] MvPolynomial.gradedAlgebra

theorem locallyProjective_fibreBase {κ : Type} [Field κ] {P V : Scheme.{0}} (fbar : P ⟶ V)
    (hproj : TraceFormula.Additivity.LocallyProjective κ fbar) {κ' : Type} [Field κ']
    (y : Spec (.of κ') ⟶ V) : TraceFormula.Additivity.LocallyProjective κ' (pullback.snd fbar y) := by
  exact locallyProjective_pullback_snd_point fbar hproj y

variable (n : ℕ)

variable [NeZero n] {κ : Type} [Field κ] [Finite κ] (p : ℕ) [Fact p.Prime] [CharP κ p]

end WeilConjectures.TraceFormula.Glue
end

end

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open WeilConjectures.ProjLine
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality.TraceFK (Model)

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false in

/-- Fibre of line chart data at a $K$-point of the base -/
theorem _root_.solution {K : Type} [Field K] {B : Type} [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
    (φ : B →ₐ[K] K) {X : Scheme.{0}} [TopologicalSpace.NoetherianSpace X]
    (u v : X ⟶ Spec (.of (Polynomial B))) [Flat u] [LocallyOfFinitePresentation u] [LocallyQuasiFinite u]
    [Flat v] [LocallyOfFinitePresentation v] [LocallyQuasiFinite v]
    {x : X ⟶ Spec (.of B)} (hu : u ≫ (P1.ιU B ≫ P1.π B) = x) (hv : v ≫ (P1.ιU B ≫ P1.π B) = x)
    (au : Model u) [IsFinite au.p] (av : Model v) [IsFinite av.p]
    (c : Model x) (hc : LocallyProjective K c.p) :
    ∃ (g' : P1 K ⟶ P1 B) (_ : IsPullback (Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom φ.toRingHom))) (P1.ιU K) (P1.ιU B) g')
      (_ : IsPullback g' (P1.π K) (P1.π B) (Spec.map (CommRingCat.ofHom φ.toRingHom)))
      (Xs : Scheme.{0}) (vX : Xs ⟶ X) (us vs : Xs ⟶ Spec (.of (Polynomial K)))
      (xs : Xs ⟶ Spec (.of K)) (aus : Model us) (avs : Model vs) (cs : Model xs)
      (vPu : aus.P ⟶ au.P) (vPv : avs.P ⟶ av.P) (vPc : cs.P ⟶ c.P),
      TopologicalSpace.NoetherianSpace Xs ∧
      Flat us ∧ LocallyOfFinitePresentation us ∧ LocallyQuasiFinite us ∧
      Flat vs ∧ LocallyOfFinitePresentation vs ∧ LocallyQuasiFinite vs ∧
      IsFinite aus.p ∧ LocallyProjective K aus.p ∧ IsFinite avs.p ∧ LocallyProjective K avs.p ∧
      LocallyProjective K cs.p ∧ us ≫ (P1.ιU K ≫ P1.π K) = xs ∧ vs ≫ (P1.ιU K ≫ P1.π K) = xs ∧
      IsPullback vX aus.j au.j vPu ∧ IsPullback vPu aus.p au.p (Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom φ.toRingHom))) ∧
      IsPullback vX avs.j av.j vPv ∧ IsPullback vPv avs.p av.p (Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom φ.toRingHom))) ∧
      IsPullback vX cs.j c.j vPc ∧ IsPullback vPc cs.p c.p (Spec.map (CommRingCat.ofHom φ.toRingHom)) := by
  subst hu
  have huv := hv.symm
  obtain ⟨g', hJ, hP⟩ := P1_baseChange_isPullback φ.toRingHom
  have hout := hJ.paste_vert hP
  let x := u ≫ (P1.ιU B ≫ P1.π B)
  let s := (Spec.map (CommRingCat.ofHom φ.toRingHom))
  let Xs := pullback x s
  let vX : Xs ⟶ X := pullback.fst x s
  let xs : Xs ⟶ Spec (.of K) := pullback.snd x s
  have hX : IsPullback vX xs x s := IsPullback.of_hasPullback x s

  let us : Xs ⟶ Spec (.of (Polynomial K)) :=
    hout.lift (vX ≫ u) xs (by rw [Category.assoc]; exact hX.w)
  let vs : Xs ⟶ Spec (.of (Polynomial K)) :=
    hout.lift (vX ≫ v) xs (by rw [Category.assoc, ← huv]; exact hX.w)
  have hus : us ≫ (P1.ιU K ≫ P1.π K) = xs := hout.lift_snd _ _ _
  have hvs : vs ≫ (P1.ιU K ≫ P1.π K) = xs := hout.lift_snd _ _ _
  have hU : IsPullback vX us u (Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom φ.toRingHom))) :=
    IsPullback.of_bot (by rw [hus]; exact hX) (hout.lift_fst _ _ _).symm hout
  have hV : IsPullback vX vs v (Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom φ.toRingHom))) :=
    IsPullback.of_bot (by rw [hvs, ← huv]; exact hX) (hout.lift_fst _ _ _).symm hout

  have mk : ∀ {w : X ⟶ Spec (.of (Polynomial B))} {ws : Xs ⟶ Spec (.of (Polynomial K))}
      (_ : IsPullback vX ws w (Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom φ.toRingHom)))) (a : Model w) [IsFinite a.p],
      ∃ (as : Model ws) (vP : as.P ⟶ a.P), IsFinite as.p ∧ LocallyProjective K as.p ∧
        IsPullback vX as.j a.j vP ∧ IsPullback vP as.p a.p (Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom φ.toRingHom))) := by
    intro w ws hW a _
    have hb : IsPullback (pullback.fst a.p (Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom φ.toRingHom)))) (pullback.snd a.p (Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom φ.toRingHom)))) a.p (Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom φ.toRingHom))) :=
      IsPullback.of_hasPullback _ _
    let js : Xs ⟶ pullback a.p (Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom φ.toRingHom))) :=
      pullback.lift (vX ≫ a.j) ws (by rw [Category.assoc, a.fac]; exact hW.w)
    have hJs : IsPullback vX js a.j (pullback.fst a.p (Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom φ.toRingHom)))) :=
      IsPullback.of_bot (by rw [pullback.lift_snd, a.fac]; exact hW) (pullback.lift_fst _ _ _).symm hb
    have : IsOpenImmersion js :=
      MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsOpenImmersion) hJs inferInstance
    let as : Model ws := { P := pullback a.p (Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom φ.toRingHom))), j := js, p := pullback.snd a.p (Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom φ.toRingHom))), fac := pullback.lift_snd _ _ _ }
    have hfin : IsFinite as.p := inferInstanceAs (IsFinite (pullback.snd a.p (Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom φ.toRingHom)))))
    refine ⟨as, pullback.fst a.p (Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom φ.toRingHom))), hfin, ?_, hJs, hb⟩
    have : IsNoetherianRing (Polynomial K) := inferInstance
    have : IsIso (WeilConjectures.TraceFormula.Additivity.PN.toSpec (Polynomial K) 0) := by
      rw [WeilConjectures.TraceFormula.Additivity.PN.toSpec_eq_π]; infer_instance
    let e := inv (WeilConjectures.TraceFormula.Additivity.PN.toSpec (Polynomial K) 0)
    have : IsProper (pullback.snd a.p (Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom φ.toRingHom))) ≫ 𝟙 _) := by rw [Category.comp_id]; infer_instance
    obtain ⟨m, ιZ, hZ, hZπ⟩ := WeilConjectures.PoincareDuality.FundSucc.exists_closedImmersion_PN_of_finite
      (𝟙 (Spec (.of (Polynomial K)))) (pullback.snd a.p (Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom φ.toRingHom)))) 0 e (by simp [e])
    have : IsClosedImmersion ιZ := hZ
    exact WeilConjectures.PoincareDuality.FundSucc.locallyProjective_of_closedImmersion K (Polynomial K)
      (pullback.snd a.p (Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom φ.toRingHom)))) m ιZ (by rw [hZπ, Category.comp_id])
  obtain ⟨aus, vPu, hfu, hpu, hJu, hPu⟩ := mk hU au
  obtain ⟨avs, vPv, hfv, hpv, hJv, hPv⟩ := mk hV av

  have hb : IsPullback (pullback.fst c.p s) (pullback.snd c.p s) c.p s := IsPullback.of_hasPullback _ _
  let cj : Xs ⟶ pullback c.p s := pullback.lift (vX ≫ c.j) xs (by rw [Category.assoc, c.fac]; exact hX.w)
  have hJc : IsPullback vX cj c.j (pullback.fst c.p s) :=
    IsPullback.of_bot (by rw [pullback.lift_snd, c.fac]; exact hX) (pullback.lift_fst _ _ _).symm hb
  have : IsOpenImmersion cj :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsOpenImmersion) hJc inferInstance
  let cs : Model xs :=
    { P := pullback c.p s, j := cj, p := pullback.snd c.p s, fac := pullback.lift_snd _ _ _ }
  have hpc : LocallyProjective K cs.p := WeilConjectures.TraceFormula.Glue.locallyProjective_fibreBase c.p hc s

  have hsφ : IsClosedImmersion s := by
    refine IsClosedImmersion.spec_of_surjective _ fun y => ⟨algebraMap K B y, ?_⟩
    simp
  have : IsClosedImmersion vX :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsClosedImmersion) hX.flip hsφ
  have hN : TopologicalSpace.NoetherianSpace Xs :=
    vX.isClosedEmbedding.isInducing.noetherianSpace
  have h1 : Flat us := MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Flat) hU inferInstance
  have h2 : LocallyOfFinitePresentation us :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @LocallyOfFinitePresentation) hU inferInstance
  have h3 : LocallyQuasiFinite us :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @LocallyQuasiFinite) hU inferInstance
  have h4 : Flat vs := MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Flat) hV inferInstance
  have h5 : LocallyOfFinitePresentation vs :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @LocallyOfFinitePresentation) hV inferInstance
  have h6 : LocallyQuasiFinite vs :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @LocallyQuasiFinite) hV inferInstance
  exact ⟨g', hJ, hP, Xs, vX, us, vs, xs, aus, avs, cs, vPu, vPv, pullback.fst c.p s, hN, h1, h2, h3, h4, h5, h6,
    hfu, hpu, hfv, hpv, hpc, hus, hvs, hJu, hPu, hJv, hPv, hJc, hb⟩

end WeilConjectures.Etale
end

end
