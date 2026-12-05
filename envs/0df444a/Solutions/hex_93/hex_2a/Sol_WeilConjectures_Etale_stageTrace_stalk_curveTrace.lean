-- Prove2me | solution 1 for WeilConjectures.Etale.stageTrace_stalk_curveTrace
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-05T11:24:04.522233+00:00
-- url     : https://prove2.me/submissions/b6e7c2b2-c590-422f-a730-d02fd50a9446

import Mathlib
import Theorems.hex_c4.hex_ba.Thm_WeilConjectures_Etale_chartConfig_baseChange
import Theorems.hex_df.hex_86.Thm_WeilConjectures_Etale_chartConfig_vHyps
import Theorems.hex_39.hex_61.Thm_WeilConjectures_Etale_chartFibre_baseChange
import Theorems.hex_16.hex_20.Thm_WeilConjectures_Etale_chartTrace_fibre_curveTrace_base
import Theorems.hex_8d.hex_8a.Thm_WeilConjectures_Etale_chartTrace_stalk_baseChange_of_fibreModel
import Theorems.hex_1b.hex_1c.Thm_WeilConjectures_Etale_fibreRestriction_eq_fiberTrace
import Theorems.hex_c4.hex_bf.Thm_WeilConjectures_Etale_germ_rep_specEtale

set_option maxHeartbeats 400000

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.stageTrace_stalk_curveTrace`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option Elab.async false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.ProjLine
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK
open WeilConjectures.CurveTrace.Nonreduced
open WeilConjectures.HigherDirectImage.Sp (constGerm)
open WeilConjectures.HigherDirectImage.Curve


local notation "𝔸¹[" A "]" => Spec (CommRingCat.of (Polynomial A))

open WeilConjectures.CompactTrace

namespace WeilConjectures.Etale.RStt

theorem tt_root {A C Ω : Type} [CommRing A] [CommRing C] [Field Ω] [IsAlgClosed Ω] (φ : A →+* C) (ρ' : C →+* Ω)
    (ρ : A →+* Ω) (hρr : ρ'.comp φ = ρ) {U P Y : Scheme.{0}} [IsIntegral Y] (j' : U ⟶ P) [IsOpenImmersion j']
    (p' : P ⟶ Y) [IsFinite p'] [Flat (j' ≫ p')] [LocallyOfFinitePresentation (j' ≫ p')]
    (cY : Y ⟶ Spec (.of Ω)) [IsProper cY] [SmoothOfRelativeDimension 1 cY] (n : ℕ) [NeZero n] (hn : (n : Ω) ≠ 0)
    {ζ : A} (hζ : ζ ^ n = 1) (hu : ∀ k : ℕ, 0 < k → k < n → IsUnit (ζ ^ k - 1))
    (hζ' : φ ζ ^ n = 1) (hu' : ∀ k : ℕ, 0 < k → k < n → IsUnit (φ ζ ^ k - 1))
    (z : ((shriek j').obj (constZN U n)).H 2) :
    chartCurveTraceValue j' p' cY n hn (isPrimitiveRoot_map n hζ' hu' ρ') z =
      chartCurveTraceValue j' p' cY n hn (isPrimitiveRoot_map n hζ hu ρ) z := by
  subst hρr
  rfl

set_option backward.isDefEq.respectTransparency.types false in

theorem tt_core (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K] {A : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    (hℓ : (ℓ : K) ≠ 0) {X : Scheme.{0}} [TopologicalSpace.NoetherianSpace X] {M P : Scheme.{0}}
    (i : X ⟶ M) [IsOpenImmersion i] (t : M ⟶ P) [IsOpenImmersion t]
    (r : M ⟶ 𝔸¹[A]) [IsFinite r] (pΓ : P ⟶ P1 A) [IsFinite pΓ]
    [Flat (i ≫ r)] [LocallyOfFinitePresentation (i ≫ r)] [LocallyQuasiFinite (i ≫ r)]
    [LocallyOfFiniteType ((pΓ ≫ P1.π A) ≫ Spec.map (CommRingCat.ofHom (algebraMap K A)))]
    [LocallyOfFiniteType (P1.π A ≫ Spec.map (CommRingCat.ofHom (algebraMap K A)))]
    [IsLocallyNoetherian (Spec (.of A))] [IsLocallyNoetherian (𝔸¹[A])]
    (hpP : LocallyProjective K pΓ) (hr : LocallyProjective K r) (hc : LocallyProjective K (pΓ ≫ P1.π A)) (hπ : LocallyProjective K (P1.π A))
    (hfac : (i ≫ t) ≫ (pΓ ≫ P1.π A) = ((i ≫ r) ≫ P1.ιU A) ≫ P1.π A)
    (hd : ∀ s' : Spec (.of A), topologicalKrullDim ↥((P1.ιU A ≫ P1.π A).base ⁻¹' {s'}) ≤ 1)
    (he : ∀ y : 𝔸¹[A], topologicalKrullDim ↥((i ≫ r).base ⁻¹' {y}) ≤ 0)
    (hY : IsUnit (ℓ : Γ(𝔸¹[A], ⊤))) (hS : IsUnit (ℓ : Γ(Spec (.of A), ⊤)))
    (hA : IsPullback t r pΓ (P1.ιU A))
    [Flat ((i ≫ t) ≫ pΓ)] [LocallyOfFinitePresentation ((i ≫ t) ≫ pΓ)]
    (hΓ : (i ≫ t) ≫ pΓ = (i ≫ r) ≫ P1.ιU A) {Ω : Type} [Field Ω] [IsAlgClosed Ω] (ρ : A →+* Ω) (s : Spec (.of Ω) ⟶ Spec (.of A))
    {v : P1 Ω ⟶ P1 A} (hv : IsPullback v (P1.π Ω) (P1.π A) (Spec.map (CommRingCat.ofHom ρ)))
    (p' : pullback (pΓ ≫ P1.π A) s ⟶ P1 Ω) [IsFinite p']
    (hP : IsPullback (pullback.fst (pΓ ≫ P1.π A) s) p' pΓ v)
    (hp' : p' ≫ P1.π Ω = pullback.snd (pΓ ≫ P1.π A) s)
    [Flat (pullback.snd (i ≫ t) (pullback.fst (pΓ ≫ P1.π A) s) ≫ p')] [LocallyOfFinitePresentation (pullback.snd (i ≫ t) (pullback.fst (pΓ ≫ P1.π A) s) ≫ p')]
    [IsIntegral (P1 Ω)] [IsProper (P1.π Ω)] [SmoothOfRelativeDimension 1 (P1.π Ω)]
    (fac : (i ≫ t) ≫ (pΓ ≫ P1.π A) = (i ≫ r) ≫ Spec.map (CommRingCat.ofHom (Polynomial.C : A →+* Polynomial A)))
    (ν : ℕ) [NeZero (ℓ ^ (ν + 1))] (hmΩ : ((ℓ ^ (ν + 1) : ℕ) : Ω) ≠ 0)
    {ζ : A} (hζ : ζ ^ (ℓ ^ (ν + 1)) = 1) (hu : ∀ k : ℕ, 0 < k → k < ℓ ^ (ν + 1) → IsUnit (ζ ^ k - 1))
    {V : Scheme.{0}} (j : V ⟶ X) [AlgebraicGeometry.Etale j]
    (eU : ToType ((Scheme.pointSmallEtale s).sheafFiber.obj
        ((higherDirectImage (pΓ ≫ P1.π A) 2).obj (sourceCoefficient (i ≫ t) j ((CurveTr.Lseq ℓ).obj ν)))) ≃+
        SmallEtaleCohomology (pullback (pΓ ≫ P1.π A) s) (sourceFiberCoefficient (i ≫ t) j (pullback.fst (pΓ ≫ P1.π A) s) ((CurveTr.Lseq ℓ).obj ν)) 2)
    (eF : ToType ((Scheme.pointSmallEtale s).sheafFiber.obj
        ((higherDirectImage (pΓ ≫ P1.π A) 2).obj (targetCoefficient (i ≫ t) ((CurveTr.Lseq ℓ).obj ν)))) ≃+
        SmallEtaleCohomology (pullback (pΓ ≫ P1.π A) s) (targetFiberCoefficient (i ≫ t) (pullback.fst (pΓ ≫ P1.π A) s) ((CurveTr.Lseq ℓ).obj ν)) 2)
    (heF : ∀ y, cohomologyToStalk (pullback.snd (pΓ ≫ P1.π A) s) 2 _
        (Sheaf.H.map (targetFiberIso (i ≫ t) (pullback.fst (pΓ ≫ P1.π A) s) ((CurveTr.Lseq ℓ).obj ν)).inv 2 (eF y)) =
      stalkBaseChange (pΓ ≫ P1.π A) s 2 (targetCoefficient (i ≫ t) ((CurveTr.Lseq ℓ).obj ν)) y)
    (htr : ∀ y, eF (stalkTrace (i ≫ t) j (pΓ ≫ P1.π A) s 2 ((CurveTr.Lseq ℓ).obj ν) y) =
      Sheaf.H.map (fiberTrace (i ≫ t) j (pullback.fst (pΓ ≫ P1.π A) s) ((CurveTr.Lseq ℓ).obj ν)) 2 (eU y))
    (w : SmallEtaleCohomology (pullback (pΓ ≫ P1.π A) s) (sourceFiberCoefficient (i ≫ t) j (pullback.fst (pΓ ≫ P1.π A) s) ((CurveTr.Lseq ℓ).obj ν)) 2)
    {C : Type} [CommRing C] [Algebra K C] [Algebra.FiniteType K C] (φ : A →+* C)
    (hφ : φ.comp (algebraMap K A) = algebraMap K C) [AlgebraicGeometry.Etale (Spec.map (CommRingCat.ofHom φ))]
    (ρ' : C →+* Ω) (hρr : ρ'.comp φ = ρ)
    (hs : (𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ')) ≫ Spec.map (CommRingCat.ofHom φ) = s)
    (x : ToType ((relHPre (pΓ ≫ P1.π A) 2 (targetCoefficient (i ≫ t) ((CurveTr.Lseq ℓ).obj ν))).obj (Opposite.op (Scheme.Etale.mk (Spec.map (CommRingCat.ofHom φ))))))
    (hx : eqToHom (congrArg (fun m : Spec (.of Ω) ⟶ Spec (.of A) =>
          (Scheme.pointSmallEtale m).sheafFiber.obj ((higherDirectImage (pΓ ≫ P1.π A) 2).obj (targetCoefficient (i ≫ t) ((CurveTr.Lseq ℓ).obj ν)))) hs)
        ((Scheme.pointSmallEtale ((𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ')) ≫
            Spec.map (CommRingCat.ofHom φ))).toPresheafFiber
          (Scheme.Etale.mk (Spec.map (CommRingCat.ofHom φ)))
          (Over.homMk (𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ')) rfl)
          ((higherDirectImage (pΓ ≫ P1.π A) 2).obj (targetCoefficient (i ≫ t) ((CurveTr.Lseq ℓ).obj ν))).obj ((toHigherDirectImage (pΓ ≫ P1.π A) 2 (targetCoefficient (i ≫ t) ((CurveTr.Lseq ℓ).obj ν))).app _ x)) =
      stalkTrace (i ≫ t) j (pΓ ≫ P1.π A) s 2 ((CurveTr.Lseq ℓ).obj ν) (eU.symm w)) :
    (Scheme.pointSmallEtale s).sheafFiber.map
        (affineLineChartTrace ℓ K hℓ A (i ≫ r) (openFiniteModel i r) ({ P := P, j := i ≫ t, p := pΓ ≫ P1.π A, fac := fac } : Model ((i ≫ r) ≫ Spec.map (CommRingCat.ofHom (Polynomial.C : A →+* Polynomial A)))) hc ν hζ hu)
        (stalkTrace (i ≫ t) j (pΓ ≫ P1.π A) s 2 ((CurveTr.Lseq ℓ).obj ν) (eU.symm w)) =
      constGerm s (ZN.{0} (ℓ ^ (ν + 1)))
        ⟨chartCurveTraceValue (pullback.snd (i ≫ t) (pullback.fst (pΓ ≫ P1.π A) s)) p' (P1.π Ω) (ℓ ^ (ν + 1)) hmΩ
          (isPrimitiveRoot_map (ℓ ^ (ν + 1)) hζ hu ρ)
          (Sheaf.H.map (fiberTrace (i ≫ t) j (pullback.fst (pΓ ≫ P1.π A) s) ((CurveTr.Lseq ℓ).obj ν)) 2 w)⟩ := by
  subst hs
  rw [eqToHom_refl, ConcreteCategory.id_apply] at hx
  obtain ⟨X', M', P', i', t', r', pΓ', vX, vM, vP, g', hi', ht', hr', hpΓ', hFl, hLF, hLQ, hFl2, hLF2, hNo,
    hpP', hA', hJc, hPc, hJι, hPg, hJf, hPf, hvP⟩ := WeilConjectures.Etale.chartConfig_baseChange φ hφ i t r pΓ hpP hA
  haveI := hi'; haveI := ht'; haveI := hr'; haveI := hpΓ'; haveI := hFl; haveI := hLF; haveI := hLQ
  haveI := hFl2; haveI := hLF2; haveI := hNo
  obtain ⟨hLT1, hLT2, hLN1, hLN2, hrr, hc', hπ', hfac', hd', he', hY', hS', hΓ', fac'⟩ :=
    WeilConjectures.Etale.chartConfig_vHyps ℓ hℓ φ hφ pΓ hc i' t' r' pΓ' hPf hA'
  haveI := hLT1; haveI := hLT2; haveI := hLN1; haveI := hLN2
  have hζ' : φ ζ ^ (ℓ ^ (ν + 1)) = 1 := by rw [← map_pow, hζ, map_one]
  have hu' : ∀ k : ℕ, 0 < k → k < ℓ ^ (ν + 1) → IsUnit (φ ζ ^ k - 1) := fun k h1 h2 ↦ by
    simpa only [map_sub, map_pow, map_one] using (hu k h1 h2).map φ
  obtain ⟨z', h1, h2⟩ := WeilConjectures.Etale.chartTrace_stalk_baseChange_of_fibreModel ℓ hℓ φ hφ i t r pΓ hc fac i' t' r' pΓ'
    hc' fac' hJc hPc hJι hPg hJf hPf ν hζ hu hζ' hu' ρ' x
  obtain ⟨v', iF, uF, hv', hJ', hP', hfst, hsnd⟩ := WeilConjectures.Etale.chartFibre_baseChange φ ρ' ρ hρr
    (i ≫ t) (i' ≫ t') hJf pΓ pΓ' hvP hPg hPf hv p' hP hp'
  have h8 := WeilConjectures.Etale.chartTrace_fibre_curveTrace_base ℓ hℓ i' t' r' pΓ' hpP' hrr hc' hπ' hfac' hd' he'
    hY' hS' hA' hΓ' ρ' hv' (pullback.snd (i ≫ t) (pullback.fst (pΓ ≫ P1.π A) ((𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ')) ≫ Spec.map (CommRingCat.ofHom φ)))) p' hJ' hP' fac' ν hmΩ hζ' hu' z'
  have hR := h2 hJ' hfst hsnd
  have hRf := WeilConjectures.Etale.fibreRestriction_eq_fiberTrace (pΓ ≫ P1.π A) ((𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ')) ≫ Spec.map (CommRingCat.ofHom φ)) (i ≫ t) j ((CurveTr.Lseq ℓ).obj ν) 2
    eU eF heF htr w _ (hR.trans (congrArg _ hx))
  rw [← hx]
  refine (h1 _ h8).trans ?_
  rw [hRf]
  exact congrArg (fun c ↦ constGerm ((𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ')) ≫ Spec.map (CommRingCat.ofHom φ)) (ZN.{0} (ℓ ^ (ν + 1))) ⟨c⟩)
    (WeilConjectures.Etale.RStt.tt_root φ ρ' ρ hρr _ p' (P1.π Ω) (ℓ ^ (ν + 1)) hmΩ hζ hu hζ' hu' _)

end WeilConjectures.Etale.RStt

set_option backward.isDefEq.respectTransparency.types false in
open WeilConjectures WeilConjectures.Etale in

/-- The chart trace on the stalk trace is the curve trace of the fibre trace -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K] {A : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    (hℓ : (ℓ : K) ≠ 0) {X : Scheme.{0}} [TopologicalSpace.NoetherianSpace X] {M P : Scheme.{0}}
    (i : X ⟶ M) [IsOpenImmersion i] (t : M ⟶ P) [IsOpenImmersion t]
    (r : M ⟶ 𝔸¹[A]) [IsFinite r] (pΓ : P ⟶ P1 A) [IsFinite pΓ]
    [Flat (i ≫ r)] [LocallyOfFinitePresentation (i ≫ r)] [LocallyQuasiFinite (i ≫ r)]
    [LocallyOfFiniteType ((pΓ ≫ P1.π A) ≫ Spec.map (CommRingCat.ofHom (algebraMap K A)))]
    [LocallyOfFiniteType (P1.π A ≫ Spec.map (CommRingCat.ofHom (algebraMap K A)))]
    [IsLocallyNoetherian (Spec (.of A))] [IsLocallyNoetherian (𝔸¹[A])]
    (hpP : LocallyProjective K pΓ) (hr : LocallyProjective K r) (hc : LocallyProjective K (pΓ ≫ P1.π A)) (hπ : LocallyProjective K (P1.π A))
    (hfac : (i ≫ t) ≫ (pΓ ≫ P1.π A) = ((i ≫ r) ≫ P1.ιU A) ≫ P1.π A)
    (hd : ∀ s' : Spec (.of A), topologicalKrullDim ↥((P1.ιU A ≫ P1.π A).base ⁻¹' {s'}) ≤ 1)
    (he : ∀ y : 𝔸¹[A], topologicalKrullDim ↥((i ≫ r).base ⁻¹' {y}) ≤ 0)
    (hY : IsUnit (ℓ : Γ(𝔸¹[A], ⊤))) (hS : IsUnit (ℓ : Γ(Spec (.of A), ⊤)))
    (hA : IsPullback t r pΓ (P1.ιU A))
    [Flat ((i ≫ t) ≫ pΓ)] [LocallyOfFinitePresentation ((i ≫ t) ≫ pΓ)]
    (hΓ : (i ≫ t) ≫ pΓ = (i ≫ r) ≫ P1.ιU A) {Ω : Type} [Field Ω] [IsAlgClosed Ω] (ρ : A →+* Ω)
    {v : P1 Ω ⟶ P1 A} (hv : IsPullback v (P1.π Ω) (P1.π A) (Spec.map (CommRingCat.ofHom ρ)))
    (p' : pullback (pΓ ≫ P1.π A) (𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ)) ⟶ P1 Ω) [IsFinite p']
    (hP : IsPullback (pullback.fst (pΓ ≫ P1.π A) (𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ))) p' pΓ v)
    (hp' : p' ≫ P1.π Ω = pullback.snd (pΓ ≫ P1.π A) (𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ)))
    [Flat (pullback.snd (i ≫ t) (pullback.fst (pΓ ≫ P1.π A) (𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ))) ≫ p')] [LocallyOfFinitePresentation (pullback.snd (i ≫ t) (pullback.fst (pΓ ≫ P1.π A) (𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ))) ≫ p')]
    [IsIntegral (P1 Ω)] [IsProper (P1.π Ω)] [SmoothOfRelativeDimension 1 (P1.π Ω)]
    (fac : (i ≫ t) ≫ (pΓ ≫ P1.π A) = (i ≫ r) ≫ Spec.map (CommRingCat.ofHom (Polynomial.C : A →+* Polynomial A)))
    (ν : ℕ) [NeZero (ℓ ^ (ν + 1))] (hmΩ : ((ℓ ^ (ν + 1) : ℕ) : Ω) ≠ 0)
    {ζ : A} (hζ : ζ ^ (ℓ ^ (ν + 1)) = 1) (hu : ∀ k : ℕ, 0 < k → k < ℓ ^ (ν + 1) → IsUnit (ζ ^ k - 1))
    {V : Scheme.{0}} (j : V ⟶ X) [AlgebraicGeometry.Etale j]
    (eU : ToType ((Scheme.pointSmallEtale (𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ))).sheafFiber.obj
        ((higherDirectImage (pΓ ≫ P1.π A) 2).obj (sourceCoefficient (i ≫ t) j ((CurveTr.Lseq ℓ).obj ν)))) ≃+
        SmallEtaleCohomology (pullback (pΓ ≫ P1.π A) (𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ))) (sourceFiberCoefficient (i ≫ t) j (pullback.fst (pΓ ≫ P1.π A) (𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ))) ((CurveTr.Lseq ℓ).obj ν)) 2)
    (eF : ToType ((Scheme.pointSmallEtale (𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ))).sheafFiber.obj
        ((higherDirectImage (pΓ ≫ P1.π A) 2).obj (targetCoefficient (i ≫ t) ((CurveTr.Lseq ℓ).obj ν)))) ≃+
        SmallEtaleCohomology (pullback (pΓ ≫ P1.π A) (𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ))) (targetFiberCoefficient (i ≫ t) (pullback.fst (pΓ ≫ P1.π A) (𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ))) ((CurveTr.Lseq ℓ).obj ν)) 2)
    (heF : ∀ y, cohomologyToStalk (pullback.snd (pΓ ≫ P1.π A) (𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ))) 2 _
        (Sheaf.H.map (targetFiberIso (i ≫ t) (pullback.fst (pΓ ≫ P1.π A) (𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ))) ((CurveTr.Lseq ℓ).obj ν)).inv 2 (eF y)) =
      stalkBaseChange (pΓ ≫ P1.π A) (𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ)) 2 (targetCoefficient (i ≫ t) ((CurveTr.Lseq ℓ).obj ν)) y)
    (htr : ∀ y, eF (stalkTrace (i ≫ t) j (pΓ ≫ P1.π A) (𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ)) 2 ((CurveTr.Lseq ℓ).obj ν) y) =
      Sheaf.H.map (fiberTrace (i ≫ t) j (pullback.fst (pΓ ≫ P1.π A) (𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ))) ((CurveTr.Lseq ℓ).obj ν)) 2 (eU y))
    (w : SmallEtaleCohomology (pullback (pΓ ≫ P1.π A) (𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ))) (sourceFiberCoefficient (i ≫ t) j (pullback.fst (pΓ ≫ P1.π A) (𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ))) ((CurveTr.Lseq ℓ).obj ν)) 2) :
    (Scheme.pointSmallEtale (𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ))).sheafFiber.map
        (affineLineChartTrace ℓ K hℓ A (i ≫ r) (openFiniteModel i r) ({ P := P, j := i ≫ t, p := pΓ ≫ P1.π A, fac := fac } : Model ((i ≫ r) ≫ Spec.map (CommRingCat.ofHom (Polynomial.C : A →+* Polynomial A)))) hc ν hζ hu)
        (stalkTrace (i ≫ t) j (pΓ ≫ P1.π A) (𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ)) 2 ((CurveTr.Lseq ℓ).obj ν) (eU.symm w)) =
      constGerm (𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ)) (ZN.{0} (ℓ ^ (ν + 1)))
        ⟨chartCurveTraceValue (pullback.snd (i ≫ t) (pullback.fst (pΓ ≫ P1.π A) (𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ)))) p' (P1.π Ω) (ℓ ^ (ν + 1)) hmΩ
          (isPrimitiveRoot_map (ℓ ^ (ν + 1)) hζ hu ρ)
          (Sheaf.H.map (fiberTrace (i ≫ t) j (pullback.fst (pΓ ≫ P1.π A) (𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ))) ((CurveTr.Lseq ℓ).obj ν)) 2 w)⟩ := by
  obtain ⟨C, iC, iKC, iFT, φ, hφ, iE, ρ', hρr, hρ, x, hx⟩ := WeilConjectures.Etale.germ_rep_specEtale (K := K)
    (pΓ ≫ P1.π A) 2 (targetCoefficient (i ≫ t) ((CurveTr.Lseq ℓ).obj ν)) ρ
    (stalkTrace (i ≫ t) j (pΓ ≫ P1.π A) (𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ)) 2 ((CurveTr.Lseq ℓ).obj ν) (eU.symm w))
  exact WeilConjectures.Etale.RStt.tt_core ℓ hℓ i t r pΓ hpP hr hc hπ hfac hd he hY hS hA hΓ ρ (𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ)) hv p' hP hp' fac ν hmΩ hζ hu j eU eF heF htr w φ hφ ρ' hρr hρ x hx
end

end
