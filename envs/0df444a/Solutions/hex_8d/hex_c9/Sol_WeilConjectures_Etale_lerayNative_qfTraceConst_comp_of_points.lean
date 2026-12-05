-- Prove2me | solution 1 for WeilConjectures.Etale.lerayNative_qfTraceConst_comp_of_points
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T04:44:15.890966+00:00
-- url     : https://prove2.me/submissions/c7b4af08-1f95-4342-9e85-92d0785c05e1

import Mathlib
import Theorems.hex_f5.hex_41.Thm_AlgebraicGeometry_section_is_closed_immersion
import Theorems.hex_33.hex_31.Thm_WeilConjectures_Etale_eq_of_pullback_rationalPoints
import Theorems.hex_e5.hex_08.Thm_WeilConjectures_Etale_lerayNative_qfTraceConst_comp_baseChange_point
import Theorems.hex_d4.hex_85.Thm_WeilConjectures_Etale_locallyProjective_of_finite_over_field
import Theorems.hex_cd.hex_51.Thm_WeilConjectures_Etale_locallyProjective_of_finite_spec

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.lerayNative_qfTraceConst_comp_of_points`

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

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

set_option backward.isDefEq.respectTransparency.types false in

private theorem zpUnf_app (ℓ : ℕ) [Fact ℓ.Prime] {U Y : Scheme.{0}} {u : U ⟶ Y} [Flat u]
    [LocallyOfFinitePresentation u] (a : Model u) [IsFinite a.p] (ν : ℕ) :
    (qfTraceConst a).app ((CurveTr.Lseq ℓ).obj ν) =
      ((Functor.associator _ _ _).hom ≫ Functor.whiskerLeft (CurveTr.Lseq ℓ) (qfTraceConst a) :
        CurveTr.Dsh ℓ U ⋙ higher a 0 ⟶ CurveTr.Dsh ℓ Y).app ν := by
  simp

private theorem zp_mk {Y Ys Z Zs : Scheme.{0}} {vY : Ys ⟶ Y} {ws : Ys ⟶ Zs} {w : Y ⟶ Z} {t : Zs ⟶ Z}
    (hW : IsPullback vY ws w t) (a : Model w) :
    ∃ (as : Model ws) (vP : as.P ⟶ a.P), IsPullback vY as.j a.j vP ∧ IsPullback vP as.p a.p t := by
  have hb : IsPullback (pullback.fst a.p t) (pullback.snd a.p t) a.p t := IsPullback.of_hasPullback _ _
  let js : Ys ⟶ pullback a.p t := pullback.lift (vY ≫ a.j) ws (by rw [Category.assoc, a.fac]; exact hW.w)
  have hJs : IsPullback vY js a.j (pullback.fst a.p t) :=
    IsPullback.of_bot (by rw [pullback.lift_snd, a.fac]; exact hW) (pullback.lift_fst _ _ _).symm hb
  have : IsOpenImmersion js :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsOpenImmersion) hJs inferInstance
  exact ⟨{ P := pullback a.p t, j := js, p := pullback.snd a.p t, fac := pullback.lift_snd _ _ _ },
    pullback.fst a.p t, hJs, hb⟩

private theorem zp_dim0 {A B : Scheme.{0}} (f : A ⟶ B) [LocallyQuasiFinite f] (y : B) :
    topologicalKrullDim ↥(f.base ⁻¹' {y}) ≤ (0 : ℕ) := by
  have hdis := f.isDiscrete_preimage_singleton y
  have : DiscreteTopology ↥(f.base ⁻¹' {y}) := isDiscrete_iff_discreteTopology.mp hdis
  exact topologicalKrullDim_zero_of_discreteTopology _

set_option maxHeartbeats 700000 in
set_option backward.isDefEq.respectTransparency.types false in

/-- Reduction of (Var 3) in degree zero to the fibres over $K$-points -/
theorem _root_.solution {K : Type} [Field K] [IsAlgClosed K] (ℓ : ℕ) [Fact ℓ.Prime]
    {T : Scheme.{0}} (w : T ⟶ Spec (.of K)) [LocallyOfFiniteType w] [IsSeparated w] [IsLocallyNoetherian T]
    (hK : ∀ {X's Xs : Scheme.{0}}
        {bs : X's ⟶ Xs} [Flat bs] [LocallyOfFinitePresentation bs] [LocallyQuasiFinite bs]
        (ms : Model bs) [IsFinite ms.p]
        {us : Xs ⟶ Spec (.of K)} [Flat us] [LocallyOfFinitePresentation us] [LocallyQuasiFinite us]
        (as : Model us) [IsFinite as.p]
        {bus : X's ⟶ Spec (.of K)} [Flat bus] [LocallyOfFinitePresentation bus] [LocallyQuasiFinite bus]
        (a's : Model bus) [IsFinite a's.p]
        [LocallyOfFiniteType (a's.p ≫ 𝟙 (Spec (.of K)))] [LocallyOfFiniteType (as.p ≫ 𝟙 (Spec (.of K)))]
        [TopologicalSpace.NoetherianSpace X's] [IsLocallyNoetherian Xs]
        (hps : LocallyProjective K a's.p) (hqs : LocallyProjective K as.p) (hrs : LocallyProjective K ms.p)
        (hs : a's.j ≫ a's.p = ((ms.j ≫ ms.p) ≫ as.j) ≫ as.p)
        (hds : ∀ s : Spec (.of K), topologicalKrullDim ↥((as.j ≫ as.p).base ⁻¹' {s}) ≤ (0 : ℕ))
        (hes : ∀ y : Xs, topologicalKrullDim ↥((ms.j ≫ ms.p).base ⁻¹' {y}) ≤ (0 : ℕ))
        (hYs : IsUnit (ℓ : Γ(Xs, ⊤))) (hSs : IsUnit (ℓ : Γ(Spec (.of K), ⊤))) (νs : ℕ),
      (lerayNativeLevelsNatIso (𝟙 (Spec (.of K))) a's.j a's.p as.j as.p ms.j ms.p hps hqs hrs hs 0 0 ℓ hds hes hYs hSs).hom.app νs ≫
          (RfShriek.higher as.j as.p (2 * 0)).map
            ((qfTraceConst ms).app ((CurveTr.Lseq ℓ).obj νs) :
              (RfShriek.higher ms.j ms.p (2 * 0)).obj ((CurveTr.Dsh ℓ X's).obj νs) ⟶ (CurveTr.Dsh ℓ Xs).obj νs) ≫
          ((qfTraceConst as).app ((CurveTr.Lseq ℓ).obj νs) :
              (RfShriek.higher as.j as.p (2 * 0)).obj ((CurveTr.Dsh ℓ Xs).obj νs) ⟶ _) =
        ((qfTraceConst a's).app ((CurveTr.Lseq ℓ).obj νs) :
            (RfShriek.higher a's.j a's.p (2 * (0 + 0))).obj ((CurveTr.Dsh ℓ X's).obj νs) ⟶ _))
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
  classical
  have hbu : b ≫ u = bu := by rw [← a'.fac, h, m.fac, Category.assoc, a.fac]
  rw [zpUnf_app ℓ m ν, zpUnf_app ℓ a ν, zpUnf_app ℓ a' ν]
  apply eq_of_pullback_rationalPoints w
  intro x hx

  have hX : IsPullback (pullback.fst u x) (pullback.snd u x) u x := IsPullback.of_hasPullback u x
  have hX' : IsPullback (pullback.fst b (pullback.fst u x)) (pullback.snd b (pullback.fst u x)) b (pullback.fst u x) :=
    IsPullback.of_hasPullback _ _
  have hX'' : IsPullback (pullback.fst b (pullback.fst u x))
      (pullback.snd b (pullback.fst u x) ≫ pullback.snd u x) bu x := by
    rw [← hbu]; exact hX'.paste_vert hX
  obtain ⟨ms, vM, hI, hR⟩ := zp_mk hX' m
  obtain ⟨as, vQ, hK', hQ⟩ := zp_mk hX a
  obtain ⟨a's, vP, hJ, hP⟩ := zp_mk hX'' a'

  have : Flat (pullback.snd u x) := MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Flat) hX inferInstance
  have : LocallyOfFinitePresentation (pullback.snd u x) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @LocallyOfFinitePresentation) hX inferInstance
  have : LocallyQuasiFinite (pullback.snd u x) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @LocallyQuasiFinite) hX inferInstance
  have : Flat (pullback.snd b (pullback.fst u x)) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Flat) hX' inferInstance
  have : LocallyOfFinitePresentation (pullback.snd b (pullback.fst u x)) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @LocallyOfFinitePresentation) hX' inferInstance
  have : LocallyQuasiFinite (pullback.snd b (pullback.fst u x)) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @LocallyQuasiFinite) hX' inferInstance
  have : IsFinite ms.p := MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsFinite) hR inferInstance
  have : IsFinite as.p := MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsFinite) hQ inferInstance
  have : IsFinite a's.p := MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsFinite) hP inferInstance
  have : LocallyOfFiniteType (a's.p ≫ 𝟙 (Spec (.of K))) := by rw [Category.comp_id]; infer_instance
  have : LocallyOfFiniteType (as.p ≫ 𝟙 (Spec (.of K))) := by rw [Category.comp_id]; infer_instance
  have : IsClosedImmersion x := AlgebraicGeometry.section_is_closed_immersion w x hx
  have : IsClosedImmersion (pullback.fst u x) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsClosedImmersion) hX.flip inferInstance
  have : IsClosedImmersion (pullback.fst b (pullback.fst u x)) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsClosedImmersion) hX'.flip inferInstance
  have : TopologicalSpace.NoetherianSpace (pullback b (pullback.fst u x) : Scheme.{0}) :=
    (pullback.fst b (pullback.fst u x)).isClosedEmbedding.isInducing.noetherianSpace
  have : IsLocallyNoetherian (pullback u x) := LocallyOfFiniteType.isLocallyNoetherian (f := pullback.snd u x)

  have : IsClosedImmersion as.j := isClosedImmersion_open_of_finite_point as.j as.p
  have : IsFinite (pullback.snd u x) := by rw [← as.fac]; infer_instance
  have hps : LocallyProjective K a's.p := locallyProjective_of_finite_spec K K a's.p
  have hqs : LocallyProjective K as.p := locallyProjective_of_finite_spec K K as.p
  have hrs : LocallyProjective K ms.p := locallyProjective_of_finite_over_field K ms.p (pullback.snd u x)
  have hfib : a's.j ≫ a's.p = ((ms.j ≫ ms.p) ≫ as.j) ≫ as.p := by
    rw [a's.fac, ms.fac, Category.assoc, as.fac]
  have hds : ∀ s : Spec (.of K), topologicalKrullDim ↥((as.j ≫ as.p).base ⁻¹' {s}) ≤ (0 : ℕ) := by
    rw [as.fac]; exact zp_dim0 _
  have hes : ∀ y : (pullback u x : Scheme.{0}), topologicalKrullDim ↥((ms.j ≫ ms.p).base ⁻¹' {y}) ≤ (0 : ℕ) := by
    rw [ms.fac]; exact zp_dim0 _
  have hSs : IsUnit (ℓ : Γ(Spec (.of K), ⊤)) := by simpa using hS.map x.appTop.hom
  have hYs : IsUnit (ℓ : Γ(pullback u x, ⊤)) := by simpa using hSs.map (pullback.snd u x).appTop.hom
  have hKx := hK ms as a's hps hqs hrs hfib hds hes hYs hSs ν
  rw [zpUnf_app ℓ ms ν, zpUnf_app ℓ as ν, zpUnf_app ℓ a's ν] at hKx
  exact lerayNative_qfTraceConst_comp_baseChange_point ℓ w m a a' hp hq hr h hd he hY hS ν x ms as a's
    hps hqs hrs hfib hds hes hYs hSs hI hR hK' hQ hJ hP hKx

end WeilConjectures.Etale
end

end
