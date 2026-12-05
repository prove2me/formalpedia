-- Prove2me | solution 1 for WeilConjectures.Etale.chartTraceIsoConclusion_succ
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-05T07:55:23.445858+00:00
-- url     : https://prove2.me/submissions/a54e1edc-8572-4dbf-9c04-ada609c0a30d

import Mathlib
import Definitions.hex_82.hex_30.Def_WeilConjectures_Etale_ChartTraceIsoConclusionHeavy
import Theorems.hex_4d.hex_fa.Thm_AlgebraicGeometry_exists_local_smooth_curve_factorization
import Theorems.hex_5a.hex_02.Thm_WeilConjectures_Etale_exists_compositeModel
import Theorems.hex_09.hex_95.Thm_WeilConjectures_Etale_exists_curve_chart_traceIso_alg
import Theorems.hex_e8.hex_86.Thm_WeilConjectures_Etale_exists_finite_locallyProjective_model_of_etale_affine
import Theorems.hex_8d.hex_f4.Thm_WeilConjectures_Etale_exists_locallyProjective_model_of_affine
import Theorems.hex_0d.hex_9f.Thm_WeilConjectures_Etale_exists_pullback_model
import Theorems.hex_b4.hex_0e.Thm_WeilConjectures_Etale_isClosed_singleton_image_of_algClosed
import Theorems.hex_48.hex_b5.Thm_WeilConjectures_Etale_isClosed_singleton_of_locallyQuasiFinite
import Theorems.hex_7d.hex_b4.Thm_WeilConjectures_Etale_polynomialLine_succIso_over
import Theorems.hex_0c.hex_ff.Thm_WeilConjectures_Etale_relativeChartAt_isIso_isoSpec_transport
import Theorems.hex_ce.hex_eb.Thm_WeilConjectures_Etale_relativeChartAt_one_isIso_of_chartLineAt
import Theorems.hex_39.hex_e7.Thm_WeilConjectures_Etale_relativeChartAt_succ_isIso_of_etale_comp
import Theorems.hex_da.hex_81.Thm_WeilConjectures_Etale_relativeChartTopLevels_isIso_of_etale_baseChange
import Theorems.hex_f1.hex_69.Thm_WeilConjectures_Etale_RelativeModel_relativePolynomialModel_baseChange

set_option maxHeartbeats 400000

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.chartTraceIsoConclusion_succ`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.ProjLine
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

namespace WeilConjectures.Etale

private lemma vs_lqf {U' Y : Scheme.{0}} (u : U' ⟶ Y) [Etale u] : LocallyQuasiFinite u := by
  rw [HasRingHomProperty.iff_appLE (P := @LocallyQuasiFinite)]
  intro U₁ V₁ e₁
  have := u.etale_appLE U₁.2 V₁.2 e₁
  algebraize [(u.appLE U₁ V₁ e₁).hom]
  exact (inferInstance : Algebra.QuasiFinite Γ(Y, U₁) Γ(U', V₁))

private lemma vs_app {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) : (f ≫ g) x = g (f x) := rfl

private lemma vs_loft (R T : Type) [CommRing R] [CommRing T] [Algebra R T] [Algebra.FiniteType R T] :
    LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap R T))) := by
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
  exact RingHom.finiteType_algebraMap.mpr inferInstance

private lemma vs_noeth {U Y : Scheme.{0}} [IsAffine U] [IsLocallyNoetherian Y] (g : U ⟶ Y)
    [LocallyOfFiniteType g] : TopologicalSpace.NoetherianSpace U := by
  have : IsLocallyNoetherian U := LocallyOfFiniteType.isLocallyNoetherian (f := g)
  have : IsNoetherian U := {}
  infer_instance

private lemma vs_vY (R : Type) [CommRing R] : IsIso (Spec.map (CommRingCat.ofHom
    (Polynomial.mapRingHom (MvPolynomial.isEmptyRingEquiv R (Fin 0)).toRingHom))) := by
  have : IsIso (CommRingCat.ofHom (Polynomial.mapRingHom (MvPolynomial.isEmptyRingEquiv R (Fin 0)).toRingHom)) :=
    (Polynomial.mapEquiv (MvPolynomial.isEmptyRingEquiv R (Fin 0))).toCommRingCatIso.isIso_hom
  infer_instance

private lemma vs_sq (R S : Type) [CommRing R] [CommRing S] (φ : R →+* S) (d : ℕ) :
    IsPullback (Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin d) φ)))
      (Spec.map (CommRingCat.ofHom (algebraMap S (MvPolynomial (Fin d) S))))
      (Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial (Fin d) R))))
      (Spec.map (CommRingCat.ofHom φ)) := by
  have h := polynomialBaseChange_isPullback (.of R) (.of S) (CommRingCat.ofHom φ) d
  simpa only [MvPolynomial.algebraMap_eq, CommRingCat.hom_ofHom] using h

set_option backward.isDefEq.respectTransparency.types false in

private theorem vs_unfold (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K] (hℓ : (ℓ : K) ≠ 0)
    (A : Type) [CommRing A] [Algebra K A] [Algebra.FiniteType K A] (d : ℕ)
    {X : Scheme.{0}} (u : X ⟶ Spec (.of (MvPolynomial (Fin d) A)))
    [Flat u] [LocallyOfFinitePresentation u] [LocallyQuasiFinite u] [TopologicalSpace.NoetherianSpace X]
    (a : Model u) [IsFinite a.p] (ha : LocallyProjective K a.p)
    (C : Model (Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin d) A)))))
    (hC : LocallyProjective K C.p)
    {f : X ⟶ Spec (.of A)} (hf : u ≫ Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin d) A))) = f)
    (c : Model f) (hc : LocallyProjective K c.p) :
    relativeChartAt ℓ hℓ A d u a ha C hC hf c hc =
      relativeChartTopLevels ℓ hℓ A d u a ha C hC ⟨c.P, c.j, c.p, by rw [c.fac, hf]⟩ hc := rfl

set_option backward.isDefEq.respectTransparency.types false in

private theorem vs_unfold' (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K] (hℓ : (ℓ : K) ≠ 0)
    (A : Type) [CommRing A] [Algebra K A] [Algebra.FiniteType K A] (d : ℕ)
    {X : Scheme.{0}} (u : X ⟶ Spec (.of (MvPolynomial (Fin d) A)))
    [Flat u] [LocallyOfFinitePresentation u] [LocallyQuasiFinite u] [TopologicalSpace.NoetherianSpace X]
    (a : Model u) [IsFinite a.p] (ha : LocallyProjective K a.p)
    (C : Model (Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin d) A)))))
    (hC : LocallyProjective K C.p)
    (c : Model (u ≫ Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin d) A)))))
    (hc : LocallyProjective K c.p) :
    relativeChartTopLevels ℓ hℓ A d u a ha C hC c hc = relativeChartAt ℓ hℓ A d u a ha C hC rfl c hc := rfl

/-- Induction step for the trace clause of Theorem 2.14 -/
theorem _root_.solution {K : Type} [Field K] [IsAlgClosed K] (n : ℕ)
    (IH : ∀ {X S : Scheme.{0}} (π : S ⟶ Spec (.of K)) [LocallyOfFiniteType π] (f : X ⟶ S)
      [SmoothOfRelativeDimension (n + 1) f] (x : X), IsClosed ({x} : Set X) →
        ChartTraceIsoConclusion π (n + 1) f x)
    {X S : Scheme.{0}} (π : S ⟶ Spec (.of K)) [LocallyOfFiniteType π] (f : X ⟶ S)
    [SmoothOfRelativeDimension (n + 1 + 1) f] (x : X) (hx : IsClosed ({x} : Set X)) :
    ChartTraceIsoConclusion π (n + 1 + 1) f x := by
  classical
  haveI : SmoothOfRelativeDimension (n + 2) f := ‹SmoothOfRelativeDimension (n + 1 + 1) f›

  obtain ⟨U₀, hxU, π₃, hπ₃et, hπ₃, hsm1, hsmY, -⟩ := exists_local_smooth_curve_factorization f n x
  obtain ⟨qY, hqY⟩ : ∃ qY, qY = (𝔸(ULift.{0} (Fin (n + 1)); S) ↘ S) := ⟨_, rfl⟩
  haveI : SmoothOfRelativeDimension (n + 1) qY := hqY ▸ hsmY
  haveI : Smooth qY := SmoothOfRelativeDimension.smooth (n + 1) qY
  haveI : Smooth f := SmoothOfRelativeDimension.smooth (n + 1 + 1) f
  obtain ⟨h, hhdef⟩ : ∃ h, h = π₃ ≫ affineCurveProjection S n := ⟨_, rfl⟩
  haveI : SmoothOfRelativeDimension 1 h := hhdef ▸ hsm1
  have hh : h ≫ qY = U₀.ι ≫ f := by
    rw [hhdef, hqY, Category.assoc, affineCurveProjection, AffineSpace.reindex_over, hπ₃]
  have hιx : U₀.ι ⟨x, hxU⟩ = x := rfl
  haveI : LocallyQuasiFinite U₀.ι := vs_lqf U₀.ι
  have hx₀ : IsClosed ({⟨x, hxU⟩} : Set U₀) :=
    isClosed_singleton_of_locallyQuasiFinite U₀.ι ⟨x, hxU⟩ (by rw [hιx]; exact hx)

  obtain ⟨Bh, iBh, aBh, ftBh, Uh, affUh, noUh, toXh, etXh, toSh, etSh, xBh, sm1h, w, wet, wlqf, hw, yh, hyh,
    hcomh, hπh, -, hlin⟩ := exists_curve_chart_traceIso_alg (qY ≫ π) h ⟨x, hxU⟩ hx₀

  obtain ⟨g₀, hg₀⟩ : ∃ g₀, g₀ = toSh ≫ qY := ⟨_, rfl⟩
  haveI : SmoothOfRelativeDimension (n + 1) g₀ := by
    rw [hg₀]; simpa only [Nat.zero_add] using (inferInstance : SmoothOfRelativeDimension (0 + (n + 1)) (toSh ≫ qY))
  haveI : LocallyQuasiFinite toXh := vs_lqf toXh
  haveI : Smooth g₀ := SmoothOfRelativeDimension.smooth (n + 1) g₀
  have hyhc : IsClosed ({yh} : Set Uh) :=
    isClosed_singleton_of_locallyQuasiFinite toXh yh (by rw [hyh]; exact hx₀)
  have hg0π : xBh ≫ g₀ ≫ π = toXh ≫ U₀.ι ≫ f ≫ π := by
    rw [hg₀, Category.assoc, ← reassoc_of% hcomh, reassoc_of% hh]
  have hpc : IsClosed ({xBh yh} : Set (Spec (.of Bh))) :=
    isClosed_singleton_image_of_algClosed (toXh ≫ U₀.ι ≫ f ≫ π) (g₀ ≫ π) xBh hg0π yh hyhc
  obtain ⟨B, iB, aB, ftB, V, affV, noV, toXV, etXV, toS, etS, xBV, v₀, v₀et, v₀lqf, hv₀, yV, hyV, hcomV, hπS,
    hTrV⟩ := IH π g₀ (xBh yh) hpc

  obtain ⟨R, iR, ⟨ι⟩⟩ : ∃ (R : Type) (_ : CommRing R), Nonempty (V ≅ Spec (.of R)) :=
    ⟨Γ(V, ⊤), inferInstance, ⟨V.isoSpec⟩⟩
  haveI : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing K B
  haveI : IsNoetherianRing Bh := Algebra.FiniteType.isNoetherianRing K Bh
  obtain ⟨ψ₀, hψ₀⟩ : ∃ ψ₀ : CommRingCat.of (MvPolynomial (Fin (n + 1)) B) ⟶ CommRingCat.of R,
      Spec.map ψ₀ = ι.inv ≫ v₀ := ⟨_, Spec.map_preimage _⟩
  have hftψ₀ : ψ₀.hom.FiniteType := by
    have : LocallyOfFiniteType (Spec.map ψ₀) := by rw [hψ₀]; infer_instance
    exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp this
  obtain ⟨algK, halgK⟩ : ∃ inst : Algebra K R,
      @algebraMap K R _ _ inst = ψ₀.hom.comp (algebraMap K (MvPolynomial (Fin (n + 1)) B)) :=
    ⟨(ψ₀.hom.comp (algebraMap K (MvPolynomial (Fin (n + 1)) B))).toAlgebra, rfl⟩
  haveI ftK : Algebra.FiniteType K R := RingHom.finiteType_algebraMap.mp (by
    rw [halgK]; exact hftψ₀.comp (RingHom.finiteType_algebraMap.mpr inferInstance))
  haveI : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing K _
  obtain ⟨ψ, hψ⟩ : ∃ ψ : MvPolynomial (Fin (n + 1)) B →ₐ[K] R, ψ.toRingHom = ψ₀.hom :=
    ⟨{ toRingHom := ψ₀.hom, commutes' := fun k => by rw [halgK]; rfl }, rfl⟩
  obtain ⟨v, hvdef⟩ : ∃ v, v = Spec.map (CommRingCat.ofHom ψ.toRingHom) := ⟨_, rfl⟩
  have hv : ι.inv ≫ v₀ = v := by rw [hvdef, hψ, CommRingCat.ofHom_hom, hψ₀]
  have vet : Etale v := by rw [← hv]; infer_instance

  obtain ⟨φh₀, hφh₀⟩ : ∃ φh₀ : CommRingCat.of Bh ⟶ CommRingCat.of R, Spec.map φh₀ = ι.inv ≫ toXV :=
    ⟨_, Spec.map_preimage _⟩
  have e1 : Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin (n + 1)) B))) =
      Spec.map (CommRingCat.ofHom (algebraMap B (MvPolynomial (Fin (n + 1)) B))) ≫
        Spec.map (CommRingCat.ofHom (algebraMap K B)) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]
  have hKc : φh₀.hom.comp (algebraMap K Bh) = ψ₀.hom.comp (algebraMap K (MvPolynomial (Fin (n + 1)) B)) := by
    have hS : Spec.map (CommRingCat.ofHom (φh₀.hom.comp (algebraMap K Bh))) =
        Spec.map (CommRingCat.ofHom (ψ₀.hom.comp (algebraMap K (MvPolynomial (Fin (n + 1)) B)))) := by
      rw [CommRingCat.ofHom_comp, CommRingCat.ofHom_comp, Spec.map_comp, Spec.map_comp, CommRingCat.ofHom_hom,
        CommRingCat.ofHom_hom, hφh₀, hψ₀, ← hπh, e1]
      simp only [Category.assoc]
      rw [show toSh ≫ qY ≫ π = g₀ ≫ π by rw [hg₀, Category.assoc], reassoc_of% hcomV, hπS, ← hv₀,
        Category.assoc]
    have := Spec.map_injective hS
    exact congrArg CommRingCat.Hom.hom this
  obtain ⟨φh, hφh⟩ : ∃ φh : Bh →ₐ[K] R, φh.toRingHom = φh₀.hom :=
    ⟨{ toRingHom := φh₀.hom, commutes' := fun k => by rw [halgK]; exact congrArg (fun F => F k) hKc }, rfl⟩
  have hρ : Spec.map (CommRingCat.ofHom φh.toRingHom) = ι.inv ≫ toXV := by
    rw [hφh, CommRingCat.ofHom_hom, hφh₀]
  haveI : Etale (Spec.map (CommRingCat.ofHom φh.toRingHom)) := by rw [hρ]; infer_instance

  haveI : IsIso (Spec.map (CommRingCat.ofHom
      (Polynomial.mapRingHom (MvPolynomial.isEmptyRingEquiv Bh (Fin 0)).toRingHom))) := by
    have : IsIso (CommRingCat.ofHom (Polynomial.mapRingHom (MvPolynomial.isEmptyRingEquiv Bh (Fin 0)).toRingHom)) :=
      (Polynomial.mapEquiv (MvPolynomial.isEmptyRingEquiv Bh (Fin 0))).toCommRingCatIso.isIso_hom
    infer_instance
  obtain ⟨w₁, hw₁def⟩ : ∃ w₁ : Uh ⟶ Spec (.of (MvPolynomial (Fin 1) Bh)),
      w₁ = w ≫ Spec.map (CommRingCat.ofHom
        (Polynomial.mapRingHom (MvPolynomial.isEmptyRingEquiv Bh (Fin 0)).toRingHom)) ≫
          (relativePolynomialSuccIso Bh 0).hom := ⟨_, rfl⟩
  have w₁et : Etale w₁ := by rw [hw₁def]; infer_instance
  haveI : LocallyQuasiFinite w₁ := vs_lqf w₁
  have hw₁ : w₁ ≫ Spec.map (CommRingCat.ofHom (algebraMap Bh (MvPolynomial (Fin 1) Bh))) = xBh := by
    rw [hw₁def, ← hw, Category.assoc, ← polynomialLine_succIso_over Bh, Category.assoc]

  have hsqh := vs_sq Bh R φh.toRingHom 1
  obtain ⟨σ, hσdef⟩ : ∃ σ, σ = Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin 1) φh.toRingHom)) :=
    ⟨_, rfl⟩
  rw [← hσdef] at hsqh
  haveI σet : Etale σ := MorphismProperty.of_isPullback (P := @Etale) hsqh.flip inferInstance
  have hX : IsPullback (pullback.fst w₁ σ) (pullback.snd w₁ σ) w₁ σ := IsPullback.of_hasPullback w₁ σ
  haveI : Etale (pullback.snd w₁ σ) := MorphismProperty.of_isPullback (P := @Etale) hX w₁et
  haveI : Etale (pullback.fst w₁ σ) := MorphismProperty.of_isPullback (P := @Etale) hX.flip σet
  haveI : IsAffine (pullback w₁ σ) := inferInstance
  haveI noU₁ : TopologicalSpace.NoetherianSpace ↥(pullback w₁ σ) := vs_noeth (pullback.snd w₁ σ)
  haveI : LocallyQuasiFinite (pullback.snd w₁ σ) := vs_lqf _

  have hsqψ := vs_sq (MvPolynomial (Fin (n + 1)) B) R ψ.toRingHom 1
  obtain ⟨v', hv'def⟩ : ∃ v', v' = Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin 1) ψ.toRingHom)) :=
    ⟨_, rfl⟩
  rw [← hv'def] at hsqψ
  haveI v'et : Etale v' := MorphismProperty.of_isPullback (P := @Etale) hsqψ.flip (hvdef ▸ vet)
  haveI : LocallyQuasiFinite v' := vs_lqf v'
  haveI : LocallyQuasiFinite v := vs_lqf v
  have hf₁' : Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial (Fin 1) R))) ≫ v = v' ≫ Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin (n + 1)) B) (MvPolynomial (Fin 1) (MvPolynomial (Fin (n + 1)) B)))) := by rw [hvdef]; exact hsqψ.w.symm
  haveI := vs_loft (MvPolynomial (Fin (n + 1)) B) (MvPolynomial (Fin 1) (MvPolynomial (Fin (n + 1)) B))
  haveI := vs_loft K (MvPolynomial (Fin 1) Bh)
  haveI := vs_loft K Bh
  haveI := vs_loft K B
  haveI := vs_loft B (MvPolynomial (Fin (n + 1)) B)
  obtain ⟨m', hm'fin, hm'⟩ := exists_finite_locallyProjective_model_of_etale_affine K (MvPolynomial (Fin 1) (MvPolynomial (Fin (n + 1)) B)) v'
  haveI := hm'fin
  obtain ⟨aV, haVfin, haV⟩ := exists_finite_locallyProjective_model_of_etale_affine K (MvPolynomial (Fin (n + 1)) B) v₀
  haveI := haVfin
  haveI : LocallyOfFiniteType xBV := by rw [← hv₀]; infer_instance
  obtain ⟨cV, hcV⟩ := exists_locallyProjective_model_of_affine K B xBV
  obtain ⟨vPC, hJC2, hPC2⟩ := WeilConjectures.Etale.RelativeModel.relativePolynomialModel_baseChange K ψ 1
  rw [← hv'def] at hJC2
  rw [← hvdef] at hPC2
  obtain ⟨c₁, hc₁⟩ := exists_locallyProjective_model_of_affine K (MvPolynomial (Fin (n + 1)) B) (v' ≫ Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin (n + 1)) B) (MvPolynomial (Fin 1) (MvPolynomial (Fin (n + 1)) B)))))
  obtain ⟨ah, hahfin, hah⟩ := exists_finite_locallyProjective_model_of_etale_affine K (MvPolynomial (Fin 1) Bh) w₁
  haveI := hahfin
  haveI : Smooth xBh := SmoothOfRelativeDimension.smooth 1 xBh
  obtain ⟨chh, hchh⟩ := exists_locallyProjective_model_of_affine K Bh xBh
  obtain ⟨ah', vPa, hJa, hPa, hah', hfin'⟩ :=
    exists_pullback_model K hX ah (Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin 1) Bh)))) hah
  haveI : IsFinite ah'.p := hfin' hahfin
  have hXc : IsPullback (pullback.fst w₁ σ) (pullback.snd w₁ σ ≫ Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial (Fin 1) R)))) (w₁ ≫ Spec.map (CommRingCat.ofHom (algebraMap Bh (MvPolynomial (Fin 1) Bh))))
      (Spec.map (CommRingCat.ofHom φh.toRingHom)) := hX.paste_vert hsqh
  obtain ⟨cc', vPc, hJc, hPc, hcc', -⟩ := exists_pullback_model K hXc
    (⟨chh.P, chh.j, chh.p, by rw [chh.fac, hw₁]⟩ : Model (w₁ ≫ Spec.map (CommRingCat.ofHom (algebraMap Bh (MvPolynomial (Fin 1) Bh)))))
    (Spec.map (CommRingCat.ofHom (algebraMap K Bh))) hchh
  obtain ⟨vPC1, hJC1, hPC1⟩ := WeilConjectures.Etale.RelativeModel.relativePolynomialModel_baseChange K φh 1

  haveI := vs_vY (MvPolynomial (Fin (n + 1)) B)
  obtain ⟨cE, hcEdef⟩ : ∃ cE, cE = pullback.snd w₁ σ ≫ v' := ⟨_, rfl⟩
  have cEet : Etale cE := by rw [hcEdef]; infer_instance
  haveI : LocallyQuasiFinite cE := vs_lqf cE
  obtain ⟨aE, haEfin, haE⟩ := exists_finite_locallyProjective_model_of_etale_affine K (MvPolynomial (Fin 1) (MvPolynomial (Fin (n + 1)) B)) cE
  haveI := haEfin
  obtain ⟨uf, hufdef⟩ : ∃ uf : pullback w₁ σ ⟶ Spec (.of (MvPolynomial (Fin (n + 1 + 1)) B)),
      uf = (cE ≫ (relativePolynomialSuccIso (MvPolynomial (Fin (n + 1)) B) 0).inv ≫ inv (Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (MvPolynomial.isEmptyRingEquiv (MvPolynomial (Fin (n + 1)) B) (Fin 0)).toRingHom)))) ≫ (relativePolynomialSuccIso B (n + 1)).hom :=
    ⟨_, rfl⟩
  have ufet : Etale uf := by rw [hufdef]; infer_instance
  have uflqf : LocallyQuasiFinite uf := vs_lqf uf
  have hcE₁ : cE = (uf ≫ (relativePolynomialSuccIso B (n + 1)).inv) ≫ Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (MvPolynomial.isEmptyRingEquiv (MvPolynomial (Fin (n + 1)) B) (Fin 0)).toRingHom)) ≫ (relativePolynomialSuccIso (MvPolynomial (Fin (n + 1)) B) 0).hom := by
    rw [hufdef]; simp
  have hw' : (uf ≫ (relativePolynomialSuccIso B (n + 1)).inv) ≫ (P1.ιU (MvPolynomial (Fin (n + 1)) B) ≫ P1.π (MvPolynomial (Fin (n + 1)) B)) = cE ≫ Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin (n + 1)) B) (MvPolynomial (Fin 1) (MvPolynomial (Fin (n + 1)) B)))) := by
    rw [hcE₁, ← polynomialLine_succIso_over (MvPolynomial (Fin (n + 1)) B)]; simp only [Category.assoc]
  have huf : uf ≫ Spec.map (CommRingCat.ofHom (algebraMap B (MvPolynomial (Fin (n + 1 + 1)) B))) =
      (cE ≫ Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin (n + 1)) B) (MvPolynomial (Fin 1) (MvPolynomial (Fin (n + 1)) B))))) ≫ Spec.map (CommRingCat.ofHom (algebraMap B (MvPolynomial (Fin (n + 1)) B))) := by
    have e : uf = (uf ≫ (relativePolynomialSuccIso B (n + 1)).inv) ≫ (relativePolynomialSuccIso B (n + 1)).hom := by
      simp
    rw [e, Category.assoc, relativePolynomialSuccIso_over, ← Category.assoc, hw']

  have hyb : Spec.map (CommRingCat.ofHom (algebraMap Bh (MvPolynomial (Fin 1) Bh))) (w₁ yh) = Spec.map (CommRingCat.ofHom φh.toRingHom) (ι.hom yV) := by
    have h1 : (w₁ ≫ Spec.map (CommRingCat.ofHom (algebraMap Bh (MvPolynomial (Fin 1) Bh)))) yh = xBh yh := by rw [hw₁]
    have h2 : Spec.map (CommRingCat.ofHom φh.toRingHom) (ι.hom yV) = toXV yV := by
      rw [hρ]
      show toXV (ι.inv (ι.hom yV)) = toXV yV
      rw [← vs_app ι.hom ι.inv, Iso.hom_inv_id]
      rfl
    exact h1.trans (hyV.symm.trans h2.symm)
  obtain ⟨z, hz1, -⟩ := AlgebraicGeometry.Scheme.Pullback.exists_preimage_pullback (f := Spec.map (CommRingCat.ofHom (algebraMap Bh (MvPolynomial (Fin 1) Bh))))
    (g := Spec.map (CommRingCat.ofHom φh.toRingHom)) (w₁ yh) (ι.hom yV) hyb
  have hzσ : σ (hsqh.isoPullback.inv z) = w₁ yh := by
    rw [← vs_app, hsqh.isoPullback_inv_fst]; exact hz1
  obtain ⟨y₁, hy₁, -⟩ := AlgebraicGeometry.Scheme.Pullback.exists_preimage_pullback (f := w₁) (g := σ) yh
    (hsqh.isoPullback.inv z) hzσ.symm

  have hcomm : (pullback.fst w₁ σ ≫ toXh ≫ U₀.ι) ≫ f = ((cE ≫ Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin (n + 1)) B) (MvPolynomial (Fin 1) (MvPolynomial (Fin (n + 1)) B))))) ≫ Spec.map (CommRingCat.ofHom (algebraMap B (MvPolynomial (Fin (n + 1)) B)))) ≫ toS := by
    have hL : (pullback.fst w₁ σ ≫ toXh ≫ U₀.ι) ≫ f =
        pullback.snd w₁ σ ≫ Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial (Fin 1) R))) ≫ ι.inv ≫ xBV ≫ toS := by
      simp only [Category.assoc]
      rw [← hh, reassoc_of% hcomh, ← hg₀, ← hw₁, Category.assoc, pullback.condition_assoc,
        reassoc_of% hsqh.w, hρ, Category.assoc, hcomV]
    have hR : ((cE ≫ Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin (n + 1)) B) (MvPolynomial (Fin 1) (MvPolynomial (Fin (n + 1)) B))))) ≫ Spec.map (CommRingCat.ofHom (algebraMap B (MvPolynomial (Fin (n + 1)) B)))) ≫ toS = pullback.snd w₁ σ ≫ Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial (Fin 1) R))) ≫ ι.inv ≫ xBV ≫ toS := by
      rw [hcEdef]; simp only [Category.assoc]
      rw [← reassoc_of% hf₁', ← hv, Category.assoc, reassoc_of% hv₀]
    rw [hL, hR]
  refine ⟨B, iB, aB, ftB, pullback w₁ σ, inferInstance, noU₁, pullback.fst w₁ σ ≫ toXh ≫ U₀.ι, inferInstance,
    toS, etS, (cE ≫ Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin (n + 1)) B) (MvPolynomial (Fin 1) (MvPolynomial (Fin (n + 1)) B))))) ≫ Spec.map (CommRingCat.ofHom (algebraMap B (MvPolynomial (Fin (n + 1)) B))), uf, ufet, uflqf, huf, y₁, ?_, hcomm, hπS, ?_⟩
  · show U₀.ι (toXh (pullback.fst w₁ σ y₁)) = x
    rw [hy₁, hyh]
    exact hιx
  intro ℓ _ hℓ a _ ha C hC c hc ν
  have hTh0 := relativeChartAt_one_isIso_of_chartLineAt ℓ hℓ Bh w hw ν
    (fun aw _ haw c hc => hlin ℓ hℓ aw haw c hc ν) w₁ hw₁def ah hah (relativePolynomialModel K Bh 1)
    (relativePolynomialModel_locallyProjective K Bh 1) hw₁ chh hchh
  rw [vs_unfold] at hTh0
  have hTh := relativeChartTopLevels_isIso_of_etale_baseChange ℓ hℓ φh 1 w₁ ah hah (relativePolynomialModel K Bh 1)
    (relativePolynomialModel_locallyProjective K Bh 1) ⟨chh.P, chh.j, chh.p, by rw [chh.fac, hw₁]⟩ hchh
    (pullback.snd w₁ σ) ah' hah' (relativePolynomialModel K R 1)
    (relativePolynomialModel_locallyProjective K R 1) cc' hcc' hJa (hσdef ▸ hPa) hJC1 hPC1 hJc hPc ν hTh0
  rw [vs_unfold'] at hTh
  have hTg := relativeChartAt_isIso_isoSpec_transport ℓ hℓ B (n + 1) R ι v₀ aV haV (relativePolynomialModel K B (n + 1))
    (relativePolynomialModel_locallyProjective K B (n + 1)) hv₀ cV hcV ν (hTrV ℓ hℓ aV haV _ _ cV hcV ν) v hv
    (by rw [← hv, Category.assoc, hv₀])
  haveI : LocallyOfFiniteType (c.p ≫ Spec.map (CommRingCat.ofHom (algebraMap K B))) := inferInstance
  haveI : LocallyOfFiniteType ((relativePolynomialModel K B (n + 1)).p ≫
      Spec.map (CommRingCat.ofHom (algebraMap K B))) := inferInstance
  obtain ⟨cEm, hcEm, -⟩ := exists_compositeModel (K := K) B (n + 1) c hc (cE ≫ Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin (n + 1)) B) (MvPolynomial (Fin 1) (MvPolynomial (Fin (n + 1)) B))))) rfl
  have key := relativeChartAt_succ_isIso_of_etale_comp ℓ hℓ B (n + 1) ψ v hvdef.symm vet v' hv'def.symm m' hm'
    (relativePolynomialModel K (MvPolynomial (Fin (n + 1)) B) 1) (relativePolynomialModel_locallyProjective K (MvPolynomial (Fin (n + 1)) B) 1)
    (⟨aV.P, ι.inv ≫ aV.j, aV.p, by rw [Category.assoc, aV.fac, hv]⟩ : Model v) haV
    (relativePolynomialModel K R 1) (relativePolynomialModel_locallyProjective K R 1) hJC2 hPC2 rfl hf₁'
    c₁ hc₁ (pullback.snd w₁ σ) ah' hah' rfl cc' hcc' cE hcEdef.symm aE haE rfl cEm hcEm
    (by rw [← hv, Category.assoc, hv₀])
    (⟨cV.P, ι.inv ≫ cV.j, cV.p, by rw [Category.assoc, cV.fac]⟩ : Model (ι.inv ≫ xBV)) hcV
    uf a ha C hC huf c hc hw' hcE₁ rfl ν hTh hTg
  exact key

end WeilConjectures.Etale
end

end
