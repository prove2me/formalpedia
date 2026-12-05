-- Prove2me | solution 1 for WeilConjectures.Etale.relativeChartData_fibre
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T10:09:01.049341+00:00
-- url     : https://prove2.me/submissions/620f5954-b4e5-474f-92a8-cfa02a783375

import Mathlib
import Definitions.hex_3a.hex_20.Def_WeilConjectures_PoincareDuality_FundSuccProjective
import Definitions.hex_b2.hex_0d.Def_WeilConjectures_PoincareDuality_TraceFKRelativePolynomialModel
import Theorems.hex_93.hex_46.Thm_WeilConjectures_TraceFormula_Glue_locallyProjective_pullback_snd_point

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.relativeChartData_fibre`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
set_option Elab.async false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.TraceFormula.Glue

open WeilConjectures.CurveTrace WeilConjectures.CurveTrace.Trace
open CoefficientComplex CoefficientComplex.Coefficients FrameClass.DerivedLocal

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

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

namespace WeilConjectures.Etale

/-- Fibre of a pair of relative charts and of their models at a $K$-point of the base -/
theorem _root_.solution {K : Type} [Field K] {A : Type} [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] (φ : A →ₐ[K] K) (d : ℕ) {X : Scheme.{0}} [TopologicalSpace.NoetherianSpace X]
    (u v : X ⟶ Spec (.of (MvPolynomial (Fin d) A)))
    [Flat u] [LocallyOfFinitePresentation u] [LocallyQuasiFinite u]
    [Flat v] [LocallyOfFinitePresentation v] [LocallyQuasiFinite v]
    {f : X ⟶ Spec (.of A)} [SmoothOfRelativeDimension d f]
    (hu : u ≫ Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin d) A))) = f)
    (hv : v ≫ Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin d) A))) = f)
    (au : Model u) [IsFinite au.p] (av : Model v) [IsFinite av.p]
    (C C' : Model (Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin d) A)))))
    (hC : LocallyProjective K C.p) (hC' : LocallyProjective K C'.p)
    (c : Model f) (hc : LocallyProjective K c.p) :
    ∃ (Xs : Scheme.{0}) (vX : Xs ⟶ X) (us vs : Xs ⟶ Spec (.of (MvPolynomial (Fin d) K)))
      (fs : Xs ⟶ Spec (.of K)) (aus : Model us) (avs : Model vs)
      (Cs C's : Model (Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin d) K)))))
      (cs : Model fs) (vPu : aus.P ⟶ au.P) (vPv : avs.P ⟶ av.P) (vPC : Cs.P ⟶ C.P) (vPC' : C's.P ⟶ C'.P)
      (vPc : cs.P ⟶ c.P),
      TopologicalSpace.NoetherianSpace Xs ∧
      Flat us ∧ LocallyOfFinitePresentation us ∧ LocallyQuasiFinite us ∧
      Flat vs ∧ LocallyOfFinitePresentation vs ∧ LocallyQuasiFinite vs ∧
      SmoothOfRelativeDimension d fs ∧
      IsFinite aus.p ∧ LocallyProjective K aus.p ∧ IsFinite avs.p ∧ LocallyProjective K avs.p ∧
      LocallyProjective K Cs.p ∧ LocallyProjective K C's.p ∧ LocallyProjective K cs.p ∧
      us ≫ Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin d) K))) = fs ∧
      vs ≫ Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin d) K))) = fs ∧
      IsPullback vX aus.j au.j vPu ∧
      IsPullback vPu aus.p au.p (Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin d) φ.toRingHom))) ∧
      IsPullback vX avs.j av.j vPv ∧
      IsPullback vPv avs.p av.p (Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin d) φ.toRingHom))) ∧
      IsPullback (Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin d) φ.toRingHom))) Cs.j C.j vPC ∧
      IsPullback vPC Cs.p C.p (Spec.map (CommRingCat.ofHom φ.toRingHom)) ∧
      IsPullback (Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin d) φ.toRingHom))) C's.j C'.j vPC' ∧
      IsPullback vPC' C's.p C'.p (Spec.map (CommRingCat.ofHom φ.toRingHom)) ∧
      IsPullback vX cs.j c.j vPc ∧ IsPullback vPc cs.p c.p (Spec.map (CommRingCat.ofHom φ.toRingHom)) := by
  subst hu
  have huv := hv.symm
  let s := Spec.map (CommRingCat.ofHom φ.toRingHom)
  let m := Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin d) φ.toRingHom))
  let πA := Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin d) A)))
  let πK := Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin d) K)))
  have sq : IsPullback m πK πA s := by
    have h := polynomialBaseChange_isPullback (.of A) (.of K) (CommRingCat.ofHom φ.toRingHom) d
    simpa only [CommRingCat.hom_ofHom, ← MvPolynomial.algebraMap_eq] using h
  let f := u ≫ πA
  let Xs := pullback f s
  let vX : Xs ⟶ X := pullback.fst f s
  let fs : Xs ⟶ Spec (.of K) := pullback.snd f s
  have hX : IsPullback vX fs f s := IsPullback.of_hasPullback f s

  let us : Xs ⟶ Spec (.of (MvPolynomial (Fin d) K)) :=
    sq.lift (vX ≫ u) fs (by rw [Category.assoc]; exact hX.w)
  let vs : Xs ⟶ Spec (.of (MvPolynomial (Fin d) K)) :=
    sq.lift (vX ≫ v) fs (by rw [Category.assoc, ← huv]; exact hX.w)
  have hus : us ≫ πK = fs := sq.lift_snd _ _ _
  have hvs : vs ≫ πK = fs := sq.lift_snd _ _ _
  have hU : IsPullback vX us u m :=
    IsPullback.of_bot (by rw [hus]; exact hX) (sq.lift_fst _ _ _).symm sq
  have hV : IsPullback vX vs v m :=
    IsPullback.of_bot (by rw [hvs, ← huv]; exact hX) (sq.lift_fst _ _ _).symm sq

  have mk : ∀ {Y Ys Z Zs : Scheme.{0}} {vY : Ys ⟶ Y} {ws : Ys ⟶ Zs} {w : Y ⟶ Z} {t : Zs ⟶ Z}
      (_ : IsPullback vY ws w t) (a : Model w),
      ∃ (as : Model ws) (vP : as.P ⟶ a.P), IsPullback vY as.j a.j vP ∧ IsPullback vP as.p a.p t ∧
        (∀ (κ : Type) [Field κ], LocallyProjective κ (pullback.snd a.p t) → LocallyProjective κ as.p) := by
    intro Y Ys Z Zs vY ws w t hW a
    have hb : IsPullback (pullback.fst a.p t) (pullback.snd a.p t) a.p t := IsPullback.of_hasPullback _ _
    let js : Ys ⟶ pullback a.p t := pullback.lift (vY ≫ a.j) ws (by rw [Category.assoc, a.fac]; exact hW.w)
    have hJs : IsPullback vY js a.j (pullback.fst a.p t) :=
      IsPullback.of_bot (by rw [pullback.lift_snd, a.fac]; exact hW) (pullback.lift_fst _ _ _).symm hb
    have : IsOpenImmersion js :=
      MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsOpenImmersion) hJs inferInstance
    exact ⟨{ P := pullback a.p t, j := js, p := pullback.snd a.p t, fac := pullback.lift_snd _ _ _ },
      pullback.fst a.p t, hJs, hb, fun _ _ h => h⟩
  have lpfin : ∀ {Z : Scheme.{0}} (p : Z ⟶ Spec (.of (MvPolynomial (Fin d) K))) [IsFinite p], LocallyProjective K p := by
    intro Z p _
    have : IsNoetherianRing (MvPolynomial (Fin d) K) := inferInstance
    have : IsIso (WeilConjectures.TraceFormula.Additivity.PN.toSpec (MvPolynomial (Fin d) K) 0) := by
      rw [WeilConjectures.TraceFormula.Additivity.PN.toSpec_eq_π]; infer_instance
    let e := inv (WeilConjectures.TraceFormula.Additivity.PN.toSpec (MvPolynomial (Fin d) K) 0)
    have : IsProper (p ≫ 𝟙 _) := by rw [Category.comp_id]; infer_instance
    obtain ⟨m, ιZ, hZ, hZπ⟩ := WeilConjectures.PoincareDuality.FundSucc.exists_closedImmersion_PN_of_finite
      (𝟙 (Spec (.of (MvPolynomial (Fin d) K)))) p 0 e (by simp [e])
    have : IsClosedImmersion ιZ := hZ
    exact WeilConjectures.PoincareDuality.FundSucc.locallyProjective_of_closedImmersion K (MvPolynomial (Fin d) K)
      p m ιZ (by rw [hZπ, Category.comp_id])
  obtain ⟨aus, vPu, hJu, hPu, -⟩ := mk hU au
  obtain ⟨avs, vPv, hJv, hPv, -⟩ := mk hV av
  obtain ⟨Cs, vPC, hJC, hPC, hpC⟩ := mk sq C
  obtain ⟨C's, vPC', hJC', hPC', hpC'⟩ := mk sq C'
  obtain ⟨cs, vPc, hJc, hPc, hpc⟩ := mk hX c
  have hfu : IsFinite aus.p :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsFinite) hPu inferInstance
  have hfv : IsFinite avs.p :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsFinite) hPv inferInstance

  have hsφ : IsClosedImmersion s := by
    refine IsClosedImmersion.spec_of_surjective _ fun y => ⟨algebraMap K A y, ?_⟩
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
  have h7 : SmoothOfRelativeDimension d fs :=
    (smoothOfRelativeDimension_isStableUnderBaseChange (n := d)).of_isPullback hX inferInstance
  exact ⟨Xs, vX, us, vs, fs, aus, avs, Cs, C's, cs, vPu, vPv, vPC, vPC', vPc, hN, h1, h2, h3, h4, h5, h6, h7,
    hfu, lpfin _, hfv, lpfin _,
    hpC K (WeilConjectures.TraceFormula.Glue.locallyProjective_fibreBase C.p hC s),
    hpC' K (WeilConjectures.TraceFormula.Glue.locallyProjective_fibreBase C'.p hC' s),
    hpc K (WeilConjectures.TraceFormula.Glue.locallyProjective_fibreBase c.p hc s),
    hus, hvs, hJu, hPu, hJv, hPv, hJC, hPC, hJC', hPC', hJc, hPc⟩

end WeilConjectures.Etale
end

end
