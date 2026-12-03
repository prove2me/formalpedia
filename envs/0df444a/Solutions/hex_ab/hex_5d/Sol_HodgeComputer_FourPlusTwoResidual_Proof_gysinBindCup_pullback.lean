-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.gysinBindCup_pullback
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T18:49:39.638227+00:00
-- url     : https://prove2.me/submissions/6d503f68-7eb9-4a8b-8c59-952c8dab4a21

import Definitions.hex_04.hex_8b.Def_HodgeComputerFPT_GysinBindCup_Part12

set_option autoImplicit false

noncomputable section

namespace FptGysinBindCup

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open FptSymbols FptMonomials FptNormContactSeed FptNormContactMap
open HodgeComputer.CechDeRham FptCech FptGysinClass FptGysinBindAlg FptGysinBindChart
open FptCechOmegaLift hiding wt5 wt5_le_two
open scoped BigOperators

private lemma wt5_compat (s : Fin 5) : FptCechOmegaLift.wt5 s = wt5 s := by
  fin_cases s <;> rfl
private lemma PhiForm_val_eq_phiFormVal {L A : Type*} [Field L] [CommRing A] [Algebra L A]
    (z : Fin 5 → A) (ω : Fin 5 → KaehlerDifferential L A) (i : Fin 5) :
    (FptCechOmegaLift.PhiForm z ω i).1 =
      FptGysinBindAlg.phiFormVal (fun s => (FptCechOmegaLift.wt5 s : A) * z s) ω i := rfl
private lemma ThetaForm_val_eq_thetaFormVal {L A : Type*} [Field L] [CommRing A] [Algebra L A]
    (z : Fin 5 → A) (ω : Fin 5 → KaehlerDifferential L A) (i j : Fin 5) :
    (FptCechOmegaLift.ThetaForm z ω i j).1 =
      FptGysinBindAlg.thetaFormVal (fun s => (FptCechOmegaLift.wt5 s : A) * z s) ω i j := rfl
private lemma thGrad_eq : CyclicGradRing.grade K FptSymbols.genericH = TKGrad := rfl

private lemma secPullback_secRes_cup {X Y : Scheme.{0}} {sX : X ⟶ Spec (CommRingCat.of K)}
    {sY : Y ⟶ Spec (CommRingCat.of K)} {f : X ⟶ Y} (hf : f ≫ sY = sX)
    {U V : Y.Opens} (hUV : V ≤ U) {W : X.Opens} (hWV : W ≤ f ⁻¹ᵁ V) (x : Sec sY U) :
    secPullback hf hWV (secRes sY hUV x) =
      secPullback hf (hWV.trans (Scheme.Hom.preimage_mono f hUV)) x := by
  change (Y.presheaf.map (homOfLE hUV).op ≫ f.appLE V W hWV).hom x =
    (f.appLE U W (hWV.trans (Scheme.Hom.preimage_mono f hUV))).hom x
  rw [Scheme.Hom.map_appLE]

private lemma secRes_secPullback_cup {X Y : Scheme.{0}} {sX : X ⟶ Spec (CommRingCat.of K)}
    {sY : Y ⟶ Spec (CommRingCat.of K)} {f : X ⟶ Y} (hf : f ≫ sY = sX)
    {U : Y.Opens} {W V : X.Opens} (hWU : W ≤ f ⁻¹ᵁ U) (hVW : V ≤ W) (x : Sec sY U) :
    secRes sX hVW (secPullback hf hWU x) = secPullback hf (hVW.trans hWU) x := by
  change (f.appLE U W hWU ≫ X.presheaf.map (homOfLE hVW).op).hom x =
    (f.appLE U V (hVW.trans hWU)).hom x
  rw [Scheme.Hom.appLE_map]

lemma tkOpen4_eq_basicOpen_Z (k : Fin 4) :
    (tkOpen4 k : (THScheme genericH_isHomogeneous).Opens) =
      letI := CyclicGradRing.gradedRing genericH_isHomogeneous
      Proj.basicOpen (CyclicGradRing.grade K FptSymbols.genericH)
        (Z_hom FptSymbols.genericH k.castSucc) := by
  fin_cases k <;> rfl

/-- `Proj.awayToSection` on `tkOpen4 k` agrees with `tkChartSecEquiv k`. -/
lemma awayToSection_eq_tkChartSecEquiv (k : Fin 4) (a : TKChartRing k) :
    (Proj.awayToSection TKGrad (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k))).hom a =
      tkChartSecEquiv k a := by
  apply (tkChartSecEquiv k).symm.injective
  rw [AlgEquiv.symm_apply_apply]
  let f := CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k)
  have hf : f ∈ TKGrad 1 := ofBase_X_mem_TKGrad k
  have hle : ⊤ ≤ (Proj.awayι TKGrad f hf Nat.zero_lt_one) ⁻¹ᵁ Proj.basicOpen TKGrad f := by
    rw [← Proj.opensRange_awayι TKGrad f hf Nat.zero_lt_one]
    exact (Proj.awayι TKGrad f hf Nat.zero_lt_one).preimage_opensRange.ge
  let U := Proj.basicOpen TKGrad f
  let iso := Proj.basicOpenIsoSpec TKGrad f hf Nat.zero_lt_one
  change (Scheme.ΓSpecIso (CommRingCat.of (HomogeneousLocalization.Away TKGrad f))).hom.hom
    (((Proj.awayι TKGrad f hf Nat.zero_lt_one).appLE U ⊤ hle).hom
      ((Proj.awayToSection TKGrad f).hom a)) = a
  have hcomp : Proj.awayToSection TKGrad f ≫
      (Proj.awayι TKGrad f hf Nat.zero_lt_one).appLE U ⊤ hle ≫
      (Scheme.ΓSpecIso (CommRingCat.of (HomogeneousLocalization.Away TKGrad f))).hom = 𝟙 _ := by
    have h1 : (Proj.awayι TKGrad f hf Nat.zero_lt_one).appLE U ⊤ hle =
        U.topIso.inv ≫ iso.inv.appTop := by
      have hle' : (⊤ : (Spec (CommRingCat.of (HomogeneousLocalization.Away TKGrad f))).Opens) ≤
          (iso.inv ≫ U.ι) ⁻¹ᵁ U := hle
      change (iso.inv ≫ U.ι).appLE U ⊤ hle' = _
      rw [← Scheme.Hom.appLE_comp_appLE (f := iso.inv) (g := U.ι) (U := U) (V := ⊤) (W := ⊤)
        (e₁ := fun x _ => x.2) (e₂ := fun _ _ => trivial)]
      congr 1
    rw [h1]
    have h2 : (Scheme.ΓSpecIso (CommRingCat.of (HomogeneousLocalization.Away TKGrad f))).hom ≫
        Proj.awayToSection TKGrad f ≫ U.topIso.inv = iso.hom.appTop := by
      rw [Proj.basicOpenIsoSpec_hom, ← Proj.basicOpenToSpec_app_top TKGrad f]
    have h3 : (Scheme.ΓSpecIso (CommRingCat.of (HomogeneousLocalization.Away TKGrad f))).hom ≫
        Proj.awayToSection TKGrad f ≫ U.topIso.inv ≫ iso.inv.appTop = 𝟙 _ := by
      rw [← Category.assoc (Proj.awayToSection TKGrad f), ← Category.assoc, h2,
        ← Scheme.Hom.comp_appTop, Iso.inv_hom_id]
      simp
    rw [← cancel_epi (Scheme.ΓSpecIso (CommRingCat.of (HomogeneousLocalization.Away TKGrad f))).hom,
      Category.comp_id, ← Category.assoc, ← Category.assoc, ← Category.assoc]
    have h4 : (((Scheme.ΓSpecIso (CommRingCat.of (HomogeneousLocalization.Away TKGrad f))).hom ≫
        Proj.awayToSection TKGrad f) ≫ U.topIso.inv) ≫ iso.inv.appTop = 𝟙 _ := by
      simpa only [Category.assoc] using h3
    rw [h4, Category.id_comp]
  exact congrArg (fun φ : CommRingCat.of (HomogeneousLocalization.Away TKGrad f) ⟶
    CommRingCat.of (HomogeneousLocalization.Away TKGrad f) => φ.hom a) hcomp

/-- Pulling back `zSec` along `π₂TH` recovers `z5Rect`. -/
lemma secPullback_zSec (k : Fin 4) {U : (THScheme genericH_isHomogeneous).Opens}
    (hU : letI := CyclicGradRing.gradedRing genericH_isHomogeneous
      U ≤ Proj.basicOpen (CyclicGradRing.grade K FptSymbols.genericH)
        (Z_hom FptSymbols.genericH k.castSucc))
    {W : U1_x_TK.Opens} (hWU : W ≤ π₂TH ⁻¹ᵁ U) (hk : W ≤ rectOpen k) (s : Fin 5) :
    secPullback π₂TH_comp_sTH hWU (zSec genericH_isHomogeneous k hU s) =
      secRes sU1xTK hk (z5Rect k s) := by
  let _ : GradedRing (CyclicGradRing.grade K FptSymbols.genericH) :=
    CyclicGradRing.gradedRing genericH_isHomogeneous
  have hUk : U ≤ tkOpen4 k := by rw [tkOpen4_eq_basicOpen_Z k]; exact hU
  let zAlg : TKChartRing k :=
    HomogeneousLocalization.Away.mk TKGrad (ofBase_X_mem_TKGrad k) (wt5 s)
      (Z_hom FptSymbols.genericH s)
      (by rw [smul_eq_mul, mul_one, ← wt5_compat s]; exact Z_hom_mem FptSymbols.genericH s)
  let zTK : Sec (sTH genericH_isHomogeneous) (tkOpen4 k) := tkChartSecEquiv k zAlg
  have hsec_eq : zSec genericH_isHomogeneous k hU s = secRes (sTH genericH_isHomogeneous) hUk zTK := by
    dsimp only [zTK]
    rw [← awayToSection_eq_tkChartSecEquiv]
    have hZ : Z_hom FptSymbols.genericH k.castSucc =
        CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k) :=
      Z_hom_castSucc FptSymbols.genericH k
    have hmk : ∀ (f : CyclicGradRing K FptSymbols.genericH) (hf : f = CyclicGradRing.ofBase (MvPolynomial.X k))
        (hfm : f ∈ TKGrad 1) (hUf : U ≤ Proj.basicOpen TKGrad f) (n : ℕ) (hn : n = wt5 s)
        (x : CyclicGradRing K FptSymbols.genericH) (hx1 : x ∈ TKGrad (n • 1)) (hx2 : x ∈ TKGrad (wt5 s • 1)),
        (Proj.awayToSection TKGrad f ≫ (THScheme genericH_isHomogeneous).presheaf.map (homOfLE hUf).op).hom
            (HomogeneousLocalization.Away.mk TKGrad hfm n x hx1) =
          secRes (sTH genericH_isHomogeneous) hUk
            ((Proj.awayToSection TKGrad (CyclicGradRing.ofBase (MvPolynomial.X k))).hom
              (HomogeneousLocalization.Away.mk TKGrad (ofBase_X_mem_TKGrad k) (wt5 s) x hx2)) := by
      intro f hf hfm hUf n hn x hx1 hx2; subst hf; subst hn; rfl
    exact hmk (Z_hom FptSymbols.genericH k.castSucc) hZ _ hU (FptCechOmegaLift.wt5 s) (wt5_compat s)
      (Z_hom FptSymbols.genericH s) _ _
  rw [hsec_eq, secPullback_secRes_cup]
  have hcomm : secPullback π₂TH_comp_sTH (hWU.trans (Scheme.Hom.preimage_mono π₂TH hUk)) zTK =
      secRes sU1xTK hk (fromTK k zAlg) := by
    have hrect : rectOpen k ≤ prodDataU1xTK.π₂ ⁻¹ᵁ tkOpen4 k :=
      prodRect_le_snd prodDataU1xTK.π₁ prodDataU1xTK.π₂ ⊤ (tkOpen4 k)
    have h1 := secRes_secPullback_cup prodDataU1xTK.h₂ hrect hk (tkChartSecEquiv k zAlg)
    change secPullback π₂TH_comp_sTH (hWU.trans (Scheme.Hom.preimage_mono π₂TH hUk)) zTK =
      secRes sU1xTK hk (secPullback prodDataU1xTK.h₂ hrect (tkChartSecEquiv k zAlg))
    rw [h1]
    have hcongr : ∀ (f g : U1_x_TK ⟶ T_K) (hfg : f = g)
        (s1 s2 : T_K ⟶ Spec (CommRingCat.of K)) (hs : s1 = s2)
        (sf : f ≫ s1 = sU1xTK) (sg : g ≫ s2 = sU1xTK)
        (hle1 : W ≤ f ⁻¹ᵁ tkOpen4 k) (hle2 : W ≤ g ⁻¹ᵁ tkOpen4 k) (x : Sec s1 (tkOpen4 k)),
        secPullback sf hle1 x = secPullback sg hle2 (hs ▸ x) := by
      intro f g hfg s1 s2 hs sf sg; subst hfg; subst hs; intro _ _ _; rfl
    exact hcongr π₂TH prodDataU1xTK.π₂ π₂TH_eq_π₂ (sTH genericH_isHomogeneous) sTK
      FptCechOmegaLift.sTH_genericH_eq_sTK π₂TH_comp_sTH prodDataU1xTK.h₂ _ _ zTK
  rw [hcomm]
  congr 1
  fin_cases s
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

/-- Pulling back `GSec` along `π₂TH` recovers `GRect`. -/
lemma secPullback_GSec (k : Fin 4) {U : (THScheme genericH_isHomogeneous).Opens}
    (hU : letI := CyclicGradRing.gradedRing genericH_isHomogeneous
      U ≤ Proj.basicOpen (CyclicGradRing.grade K FptSymbols.genericH)
        (Z_hom FptSymbols.genericH k.castSucc))
    {W : U1_x_TK.Opens} (hWU : W ≤ π₂TH ⁻¹ᵁ U) (hk : W ≤ rectOpen k) (s : Fin 5) :
    secPullback π₂TH_comp_sTH hWU (GSec genericH_isHomogeneous k hU s) =
      secRes sU1xTK hk (GRect k s) := by
  refine Fin.lastCases ?_ (fun j => ?_) s
  · change secPullback π₂TH_comp_sTH hWU (GSec genericH_isHomogeneous k hU 4) =
      secRes sU1xTK hk (GRect k 4)
    rw [GSec_last, map_smul, map_pow, secPullback_zSec k hU hWU hk 4, z5Rect_last]
    change (3 : K) • secRes sU1xTK hk (uRect k) ^ 2 = secRes sU1xTK hk (3 * uRect k ^ 2)
    rw [Algebra.smul_def, map_mul, map_pow, map_ofNat, map_ofNat]
  · rw [GSec_castSucc, GRect_castSucc]
    have hcomp : ∀ Q : MvPolynomial (Fin 4) K,
        secPullback π₂TH_comp_sTH hWU (MvPolynomial.aeval (fun i : Fin 4 => zSec genericH_isHomogeneous k hU i.castSucc) Q) =
          secRes sU1xTK hk (dehom k (MvPolynomial.map (algebraMap K R1) Q)) := fun Q => by
      induction Q using MvPolynomial.induction_on with
      | C c =>
        simp only [MvPolynomial.aeval_C, MvPolynomial.map_C, dehom_C, AlgHom.commutes]
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p i hp =>
        simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.map_X, dehom_X, hp]
        rw [secPullback_zSec k hU hWU hk i.castSucc, z5Rect_castSucc]
    exact hcomp (MvPolynomial.pderiv j FptSymbols.genericH)

/-- Pulling back `RSec` along `π₂TH` recovers `RRect`. -/
lemma secPullback_RSec (k : Fin 4) {U : (THScheme genericH_isHomogeneous).Opens}
    (hU : letI := CyclicGradRing.gradedRing genericH_isHomogeneous
      U ≤ Proj.basicOpen (CyclicGradRing.grade K FptSymbols.genericH)
        (Z_hom FptSymbols.genericH k.castSucc))
    {W : U1_x_TK.Opens} (hWU : W ≤ π₂TH ⁻¹ᵁ U) (hk : W ≤ rectOpen k) :
    secPullback π₂TH_comp_sTH hWU (RSec genericH_isHomogeneous P4_test_isHomogeneous k hU) =
      secRes sU1xTK hk (RRect k) := by
  rw [RSec_eq_aeval_mul, map_mul, secPullback_zSec k hU hWU hk 4, z5Rect_last,
    P4_test, map_mul, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_X,
    map_mul, map_pow,
    show Fin.castSucc (0 : Fin 4) = (0 : Fin 5) from rfl,
    show Fin.castSucc (2 : Fin 4) = (2 : Fin 5) from rfl,
    secPullback_zSec k hU hWU hk 0, secPullback_zSec k hU hWU hk 2]
  dsimp only [RRect]
  simp only [show (0 : Fin 5) = Fin.castSucc (0 : Fin 4) from rfl,
    show (2 : Fin 5) = Fin.castSucc (2 : Fin 4) from rfl,
    z5Rect_castSucc, map_mul, map_pow, dehom_X]
  ring

/-- Pulling back `GInvSec` along `π₂TH` gives a two-sided inverse to `secRes (GRect k i)`. -/
lemma secPullback_GInvSec_mul_GRect (i : Fin 5) (k : Fin 4)
    {U : (THScheme genericH_isHomogeneous).Opens}
    (hU : letI := CyclicGradRing.gradedRing genericH_isHomogeneous
      U ≤ Proj.basicOpen (CyclicGradRing.grade K FptSymbols.genericH)
        (G_hom FptSymbols.genericH i * Z_hom FptSymbols.genericH k.castSucc))
    {W : U1_x_TK.Opens} (hWU : W ≤ π₂TH ⁻¹ᵁ U) (hk : W ≤ rectOpen k) :
    secPullback π₂TH_comp_sTH hWU (GInvSec genericH_isHomogeneous i k hU) *
        secRes sU1xTK hk (GRect k i) = 1 := by
  have hUZ := hU.trans (basicOpen_gk_le_Z genericH_isHomogeneous i k)
  rw [← secPullback_GSec k hUZ hWU hk i, ← map_mul, GInvSec_mul_GSec, map_one]

/-- Pulling back `PhiForm` on `T_K` recovers `phiFormVal` on `U₁ ×_K T_K`. -/
lemma deRhamMap_secPullback_PhiForm (k : Fin 4) {U : (THScheme genericH_isHomogeneous).Opens}
    (hU : letI := CyclicGradRing.gradedRing genericH_isHomogeneous
      U ≤ Proj.basicOpen (CyclicGradRing.grade K FptSymbols.genericH)
        (Z_hom FptSymbols.genericH k.castSucc))
    {W : U1_x_TK.Opens} (hWU : W ≤ π₂TH ⁻¹ᵁ U) (hk : W ≤ rectOpen k) (i : Fin 5) :
    (deRhamMap (secPullback π₂TH_comp_sTH hWU) 3
        (FptCechOmegaLift.PhiForm (zSec genericH_isHomogeneous k hU)
          (fun s => KaehlerDifferential.D K _ (zSec genericH_isHomogeneous k hU s)) i)).1 =
      phiFormVal (secRes sU1xTK hk ∘ v5Rect k)
        (fun s => KaehlerDifferential.D K (Sec sU1xTK W) (secRes sU1xTK hk (z5Rect k s))) i := by
  rw [deRhamMap_PhiForm, PhiForm_val_eq_phiFormVal]
  have hz : (secPullback π₂TH_comp_sTH hWU ∘ zSec genericH_isHomogeneous k hU) =
      secRes sU1xTK hk ∘ z5Rect k :=
    funext fun s => secPullback_zSec k hU hWU hk s
  have hDz : (kaehlerMap (secPullback π₂TH_comp_sTH hWU) ∘
        fun s => KaehlerDifferential.D K _ (zSec genericH_isHomogeneous k hU s)) =
      fun s => KaehlerDifferential.D K (Sec sU1xTK W) (secRes sU1xTK hk (z5Rect k s)) :=
    funext fun s => by simp only [Function.comp_apply, kaehlerMap_D, secPullback_zSec k hU hWU hk s]
  have hv : (fun s => (FptCechOmegaLift.wt5 s : Sec sU1xTK W) * (secRes sU1xTK hk ∘ z5Rect k) s) =
      secRes sU1xTK hk ∘ v5Rect k :=
    funext fun s => by simp only [Function.comp_apply, v5Rect, map_mul, map_natCast, wt5_compat]
  rw [hz, hDz, hv]

/-- Pulling back `ThetaForm` on `T_K` recovers `thetaFormVal` on `U₁ ×_K T_K`. -/
lemma deRhamMap_secPullback_ThetaForm (k : Fin 4) {U : (THScheme genericH_isHomogeneous).Opens}
    (hU : letI := CyclicGradRing.gradedRing genericH_isHomogeneous
      U ≤ Proj.basicOpen (CyclicGradRing.grade K FptSymbols.genericH)
        (Z_hom FptSymbols.genericH k.castSucc))
    {W : U1_x_TK.Opens} (hWU : W ≤ π₂TH ⁻¹ᵁ U) (hk : W ≤ rectOpen k) (i j : Fin 5) :
    (deRhamMap (secPullback π₂TH_comp_sTH hWU) 2
        (FptCechOmegaLift.ThetaForm (zSec genericH_isHomogeneous k hU)
          (fun s => KaehlerDifferential.D K _ (zSec genericH_isHomogeneous k hU s)) i j)).1 =
      thetaFormVal (secRes sU1xTK hk ∘ v5Rect k)
        (fun s => KaehlerDifferential.D K (Sec sU1xTK W) (secRes sU1xTK hk (z5Rect k s))) i j := by
  rw [deRhamMap_ThetaForm, ThetaForm_val_eq_thetaFormVal]
  have hz : (secPullback π₂TH_comp_sTH hWU ∘ zSec genericH_isHomogeneous k hU) =
      secRes sU1xTK hk ∘ z5Rect k :=
    funext fun s => secPullback_zSec k hU hWU hk s
  have hDz : (kaehlerMap (secPullback π₂TH_comp_sTH hWU) ∘
        fun s => KaehlerDifferential.D K _ (zSec genericH_isHomogeneous k hU s)) =
      fun s => KaehlerDifferential.D K (Sec sU1xTK W) (secRes sU1xTK hk (z5Rect k s)) :=
    funext fun s => by simp only [Function.comp_apply, kaehlerMap_D, secPullback_zSec k hU hWU hk s]
  have hv : (fun s => (FptCechOmegaLift.wt5 s : Sec sU1xTK W) * (secRes sU1xTK hk ∘ z5Rect k) s) =
      secRes sU1xTK hk ∘ v5Rect k :=
    funext fun s => by simp only [Function.comp_apply, v5Rect, map_mul, map_natCast, wt5_compat]
  rw [hz, hDz, hv]

/-- `π₂TH⁻¹(D_+(G_i · x_k))` equals the basic open `D_+(GRect k i)` inside `rectOpen k`. -/
lemma preimage_basicOpen_gk_eq_basicOpen (i : Fin 5) (k : Fin 4) :
    letI := CyclicGradRing.gradedRing genericH_isHomogeneous
    π₂TH ⁻¹ᵁ Proj.basicOpen (CyclicGradRing.grade K FptSymbols.genericH)
        (G_hom FptSymbols.genericH i * Z_hom FptSymbols.genericH k.castSucc) =
      U1_x_TK.basicOpen (secToΓ sU1xTK (rectOpen k) (GRect k i)) := by
  let _ : GradedRing (CyclicGradRing.grade K FptSymbols.genericH) :=
    CyclicGradRing.gradedRing genericH_isHomogeneous
  let xk := CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k)
  let gi := G_hom FptSymbols.genericH i
  have hgi_mem : gi ∈ TKGrad (6 - wt5 i) := by
    rw [← wt5_compat i]; exact G_hom_mem genericH_isHomogeneous i
  have hgi_pos : 0 < 6 - wt5 i := by fin_cases i <;> decide
  let gAlg : TKChartRing k :=
    HomogeneousLocalization.Away.mk TKGrad (ofBase_X_mem_TKGrad k) (6 - wt5 i) gi
      (by rw [smul_eq_mul, mul_one]; exact hgi_mem)
  have hDgk_tk : Proj.basicOpen TKGrad (gi * Z_hom FptSymbols.genericH k.castSucc) =
      T_K.basicOpen (secToΓ sTK (tkOpen4 k) (tkChartSecEquiv k gAlg)) := by
    let ιk := Proj.awayι TKGrad xk (ofBase_X_mem_TKGrad k) Nat.zero_lt_one
    have hrk : ιk.opensRange = tkOpen4 k :=
      Proj.opensRange_awayι TKGrad xk (ofBase_X_mem_TKGrad k) Nat.zero_lt_one
    have hle : ⊤ ≤ ιk ⁻¹ᵁ tkOpen4 k := by rw [← hrk]; exact ιk.preimage_opensRange.ge
    have hmul_eq : Proj.basicOpen TKGrad (gi * Z_hom FptSymbols.genericH k.castSucc) =
        Proj.basicOpen TKGrad gi ⊓ tkOpen4 k := by
      rw [Z_hom_castSucc]; apply Opens.ext; ext p
      change gi * xk ∉ p.asHomogeneousIdeal ↔ gi ∉ p.asHomogeneousIdeal ∧ xk ∉ p.asHomogeneousIdeal
      constructor
      · intro h; exact ⟨fun h1 => h (Ideal.mul_mem_right _ _ h1), fun h2 => h (Ideal.mul_mem_left _ _ h2)⟩
      · rintro ⟨h1, h2⟩ hm; exact (p.isPrime.mem_or_mem hm).elim h1 h2
    have helem : HomogeneousLocalization.Away.isLocalizationElem (ofBase_X_mem_TKGrad k) hgi_mem = gAlg := by
      apply HomogeneousLocalization.val_injective
      simp only [HomogeneousLocalization.Away.isLocalizationElem, gAlg,
        HomogeneousLocalization.Away.mk, HomogeneousLocalization.val_mk, pow_one]
    have hpre_LHS : ιk ⁻¹ᵁ Proj.basicOpen TKGrad (gi * Z_hom FptSymbols.genericH k.castSucc) =
        PrimeSpectrum.basicOpen gAlg := by
      rw [hmul_eq, Scheme.Hom.preimage_inf, eq_top_iff.mpr hle, inf_top_eq, ← helem]
      exact Proj.awayι_preimage_basicOpen TKGrad (ofBase_X_mem_TKGrad k) Nat.zero_lt_one hgi_mem hgi_pos
    have hpre_RHS : ιk ⁻¹ᵁ T_K.basicOpen (secToΓ sTK (tkOpen4 k) (tkChartSecEquiv k gAlg)) =
        PrimeSpectrum.basicOpen gAlg := by
      rw [Scheme.preimage_basicOpen]
      have hres_top := Scheme.basicOpen_res (Spec (CommRingCat.of (TKChartRing k)))
        ((ιk.app (tkOpen4 k)).hom (secToΓ sTK (tkOpen4 k) (tkChartSecEquiv k gAlg)))
        (homOfLE hle).op
      rw [top_inf_eq] at hres_top
      rw [← hres_top]
      change (Spec (CommRingCat.of (TKChartRing k))).basicOpen
        ((ιk.appLE (tkOpen4 k) ⊤ hle).hom (tkChartSecEquiv k gAlg)) = _
      rw [basicOpen_eq_of_affine']
      have hinv : (Scheme.ΓSpecIso (CommRingCat.of (TKChartRing k))).hom
          ((ιk.appLE (tkOpen4 k) ⊤ hle).hom (tkChartSecEquiv k gAlg)) = gAlg :=
        (tkChartSecEquiv k).symm_apply_apply gAlg
      rw [hinv]
    have hpre_eq := hpre_LHS.trans hpre_RHS.symm
    apply Opens.ext; ext p; constructor
    · intro hp
      have hpk : p ∈ tkOpen4 k := (hmul_eq ▸ hp).2
      obtain ⟨q, hqp⟩ := hrk.symm ▸ hpk
      have hq : q ∈ ιk ⁻¹ᵁ Proj.basicOpen TKGrad (gi * Z_hom FptSymbols.genericH k.castSucc) := by
        rw [Scheme.Hom.mem_preimage, hqp]; exact hp
      rw [hpre_eq, Scheme.Hom.mem_preimage, hqp] at hq
      exact hq
    · intro hp
      obtain ⟨q, hqp⟩ := hrk.symm ▸ T_K.basicOpen_le _ hp
      have hq : q ∈ ιk ⁻¹ᵁ T_K.basicOpen (secToΓ sTK (tkOpen4 k) (tkChartSecEquiv k gAlg)) := by
        rw [Scheme.Hom.mem_preimage, hqp]; exact hp
      rw [← hpre_eq, Scheme.Hom.mem_preimage, hqp] at hq
      exact hq
  -- Identify `secPullback π₂TH (tkChartSecEquiv k gAlg) = GRect k i`!
  have hGSec_eq : GSec genericH_isHomogeneous k (tkOpen4_eq_basicOpen_Z k).le i =
      tkChartSecEquiv k gAlg := by
    rw [← awayToSection_eq_tkChartSecEquiv]
    have hZ : Z_hom FptSymbols.genericH k.castSucc = xk := Z_hom_castSucc FptSymbols.genericH k
    have hmk : ∀ (f : CyclicGradRing K FptSymbols.genericH) (hf : f = xk)
        (hfm : f ∈ TKGrad 1) (hUf : tkOpen4 k ≤ Proj.basicOpen TKGrad f) (n : ℕ) (hn : n = 6 - wt5 i)
        (x : CyclicGradRing K FptSymbols.genericH) (hx1 : x ∈ TKGrad (n • 1)) (hx2 : x ∈ TKGrad ((6 - wt5 i) • 1)),
        (Proj.awayToSection TKGrad f ≫ (THScheme genericH_isHomogeneous).presheaf.map (homOfLE hUf).op).hom
            (HomogeneousLocalization.Away.mk TKGrad hfm n x hx1) =
          (Proj.awayToSection TKGrad xk).hom
            (HomogeneousLocalization.Away.mk TKGrad (ofBase_X_mem_TKGrad k) (6 - wt5 i) x hx2) := by
      intro f hf hfm hUf n hn x hx1 hx2; subst hf; subst hn
      change (Proj.awayToSection TKGrad xk ≫ T_K.presheaf.map (𝟙 _)).hom _ = _
      rw [CategoryTheory.Functor.map_id, Category.comp_id]
    exact hmk (Z_hom FptSymbols.genericH k.castSucc) hZ _ (tkOpen4_eq_basicOpen_Z k).le
      (6 - FptCechOmegaLift.wt5 i) (by rw [wt5_compat]) gi _ _
  have hpb_G : secPullback prodDataU1xTK.h₂ (prodRect_le_snd prodDataU1xTK.π₁ prodDataU1xTK.π₂ ⊤ (tkOpen4 k))
      (tkChartSecEquiv k gAlg) = GRect k i := by
    have h1 := secPullback_GSec k (tkOpen4_eq_basicOpen_Z k).le
      (by rw [π₂TH_eq_π₂, ← rectOpen_eq_preimage]) (le_refl (rectOpen k)) i
    rw [secRes_id, AlgHom.id_apply, hGSec_eq] at h1
    have hcongr : ∀ (f g : U1_x_TK ⟶ T_K) (hfg : f = g)
        (s1 s2 : T_K ⟶ Spec (CommRingCat.of K)) (hs : s1 = s2)
        (sf : f ≫ s1 = sU1xTK) (sg : g ≫ s2 = sU1xTK)
        (hle1 : rectOpen k ≤ f ⁻¹ᵁ tkOpen4 k) (hle2 : rectOpen k ≤ g ⁻¹ᵁ tkOpen4 k) (x : Sec s1 (tkOpen4 k)),
        secPullback sf hle1 x = secPullback sg hle2 (hs ▸ x) := by
      intro f g hfg s1 s2 hs sf sg; subst hfg; subst hs; intro _ _ _; rfl
    exact (hcongr π₂TH prodDataU1xTK.π₂ π₂TH_eq_π₂ (sTH genericH_isHomogeneous) sTK
      FptCechOmegaLift.sTH_genericH_eq_sTK π₂TH_comp_sTH prodDataU1xTK.h₂ _ _
      (tkChartSecEquiv k gAlg)).symm.trans h1
  change π₂TH ⁻¹ᵁ Proj.basicOpen TKGrad (gi * Z_hom FptSymbols.genericH k.castSucc) = _
  rw [π₂TH_eq_π₂, hDgk_tk, Scheme.preimage_basicOpen]
  have hres := Scheme.basicOpen_res U1_x_TK
    ((prodDataU1xTK.π₂.app (tkOpen4 k)).hom (secToΓ sTK (tkOpen4 k) (tkChartSecEquiv k gAlg)))
    (homOfLE (prodRect_le_snd prodDataU1xTK.π₁ prodDataU1xTK.π₂ ⊤ (tkOpen4 k))).op
  have hle_bo : U1_x_TK.basicOpen
      ((prodDataU1xTK.π₂.app (tkOpen4 k)).hom (secToΓ sTK (tkOpen4 k) (tkChartSecEquiv k gAlg))) ≤
      prodRect prodDataU1xTK.π₁ prodDataU1xTK.π₂ ⊤ (tkOpen4 k) := by
    change _ ≤ rectOpen k
    rw [rectOpen_eq_preimage k]; exact U1_x_TK.basicOpen_le _
  rw [inf_eq_right.mpr hle_bo] at hres
  rw [← hres]
  exact congrArg U1_x_TK.basicOpen hpb_G

private lemma rectOpen_inf_rectOpen_eq_basicOpen (ℓ k : Fin 4) :
    rectOpen ℓ ⊓ rectOpen k = U1_x_TK.basicOpen (secToΓ sU1xTK (rectOpen k) (coordRect k ℓ)) := by
  have h1 : tkOpen4 ℓ ⊓ tkOpen4 k =
      T_K.basicOpen (secToΓ sTK (tkOpen4 k) (tkChartSecEquiv k (tkCoordAlg k ℓ))) := by
    let xk := CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k)
    let ιk := Proj.awayι TKGrad xk (ofBase_X_mem_TKGrad k) Nat.zero_lt_one
    have hrk : ιk.opensRange = tkOpen4 k :=
      Proj.opensRange_awayι TKGrad xk (ofBase_X_mem_TKGrad k) Nat.zero_lt_one
    have hle : ⊤ ≤ ιk ⁻¹ᵁ tkOpen4 k := by rw [← hrk]; exact ιk.preimage_opensRange.ge
    have helem : HomogeneousLocalization.Away.isLocalizationElem
        (ofBase_X_mem_TKGrad k) (ofBase_X_mem_TKGrad ℓ) = tkCoordAlg k ℓ := by
      apply HomogeneousLocalization.val_injective
      simp only [HomogeneousLocalization.Away.isLocalizationElem, tkCoordAlg,
        HomogeneousLocalization.Away.mk, HomogeneousLocalization.val_mk, pow_one]
    have hpre_LHS : ιk ⁻¹ᵁ (tkOpen4 ℓ ⊓ tkOpen4 k) = PrimeSpectrum.basicOpen (tkCoordAlg k ℓ) := by
      rw [Scheme.Hom.preimage_inf, eq_top_iff.mpr hle, inf_top_eq, ← helem]
      exact Proj.awayι_preimage_basicOpen TKGrad (ofBase_X_mem_TKGrad k) Nat.zero_lt_one
        (ofBase_X_mem_TKGrad ℓ) Nat.zero_lt_one
    have hpre_RHS : ιk ⁻¹ᵁ T_K.basicOpen (secToΓ sTK (tkOpen4 k) (tkChartSecEquiv k (tkCoordAlg k ℓ))) =
        PrimeSpectrum.basicOpen (tkCoordAlg k ℓ) := by
      rw [Scheme.preimage_basicOpen]
      have hres_top := Scheme.basicOpen_res (Spec (CommRingCat.of (TKChartRing k)))
        ((ιk.app (tkOpen4 k)).hom (secToΓ sTK (tkOpen4 k) (tkChartSecEquiv k (tkCoordAlg k ℓ))))
        (homOfLE hle).op
      rw [top_inf_eq] at hres_top
      rw [← hres_top]
      change (Spec (CommRingCat.of (TKChartRing k))).basicOpen
        ((ιk.appLE (tkOpen4 k) ⊤ hle).hom (tkChartSecEquiv k (tkCoordAlg k ℓ))) = _
      rw [basicOpen_eq_of_affine']
      have hinv : (Scheme.ΓSpecIso (CommRingCat.of (TKChartRing k))).hom
          ((ιk.appLE (tkOpen4 k) ⊤ hle).hom (tkChartSecEquiv k (tkCoordAlg k ℓ))) =
          tkCoordAlg k ℓ :=
        (tkChartSecEquiv k).symm_apply_apply (tkCoordAlg k ℓ)
      rw [hinv]
    have hpre_eq := hpre_LHS.trans hpre_RHS.symm
    apply Opens.ext; ext p; constructor
    · intro hp
      obtain ⟨q, hqp⟩ := hrk.symm ▸ hp.2
      have hq : q ∈ ιk ⁻¹ᵁ (tkOpen4 ℓ ⊓ tkOpen4 k) := by rw [Scheme.Hom.mem_preimage, hqp]; exact hp
      rw [hpre_eq, Scheme.Hom.mem_preimage, hqp] at hq; exact hq
    · intro hp
      obtain ⟨q, hqp⟩ := hrk.symm ▸ T_K.basicOpen_le _ hp
      have hq : q ∈ ιk ⁻¹ᵁ T_K.basicOpen (secToΓ sTK (tkOpen4 k) (tkChartSecEquiv k (tkCoordAlg k ℓ))) := by
        rw [Scheme.Hom.mem_preimage, hqp]; exact hp
      rw [← hpre_eq, Scheme.Hom.mem_preimage, hqp] at hq; exact hq
  have hpre := congrArg (prodDataU1xTK.π₂ ⁻¹ᵁ ·) h1
  rw [Scheme.Hom.preimage_inf, ← rectOpen_eq_preimage ℓ, ← rectOpen_eq_preimage k,
    Scheme.preimage_basicOpen] at hpre
  have hres_g1 := Scheme.basicOpen_res U1_x_TK
    ((prodDataU1xTK.π₂.app (tkOpen4 k)).hom (secToΓ sTK (tkOpen4 k) (tkChartSecEquiv k (tkCoordAlg k ℓ))))
    (homOfLE (prodRect_le_snd prodDataU1xTK.π₁ prodDataU1xTK.π₂ ⊤ (tkOpen4 k))).op
  have hle_bo : U1_x_TK.basicOpen
      ((prodDataU1xTK.π₂.app (tkOpen4 k)).hom (secToΓ sTK (tkOpen4 k) (tkChartSecEquiv k (tkCoordAlg k ℓ)))) ≤
      prodRect prodDataU1xTK.π₁ prodDataU1xTK.π₂ ⊤ (tkOpen4 k) := by
    change _ ≤ rectOpen k
    rw [rectOpen_eq_preimage k]; exact U1_x_TK.basicOpen_le _
  rw [inf_eq_right.mpr hle_bo] at hres_g1
  exact hpre.trans hres_g1.symm

private lemma basicOpen_inf_rectOpen_eq_basicOpen (ℓ k : Fin 4)
    (gℓ : Sec sU1xTK (rectOpen ℓ)) (gk : Sec sU1xTK (rectOpen k)) (w : ℕ)
    (hscale : secRes sU1xTK (inf_le_left : rectOpen ℓ ⊓ rectOpen k ≤ rectOpen ℓ) gℓ =
      (mkRectTransData k ℓ inf_le_right inf_le_left).L.1 ^ w *
        secRes sU1xTK (inf_le_right : rectOpen ℓ ⊓ rectOpen k ≤ rectOpen k) gk) :
    U1_x_TK.basicOpen (secToΓ sU1xTK (rectOpen ℓ) gℓ) ⊓ rectOpen k =
      U1_x_TK.basicOpen (secToΓ sU1xTK (rectOpen k) (coordRect k ℓ * gk)) := by
  set W := rectOpen ℓ ⊓ rectOpen k
  have hWk : W ≤ rectOpen k := inf_le_right
  have hWℓ : W ≤ rectOpen ℓ := inf_le_left
  have hrect := rectOpen_inf_rectOpen_eq_basicOpen ℓ k
  have hres_ℓ : U1_x_TK.basicOpen (secToΓ sU1xTK (rectOpen ℓ) gℓ) ⊓ rectOpen k =
      U1_x_TK.basicOpen (secToΓ sU1xTK W (secRes sU1xTK hWℓ gℓ)) := by
    have h1 := Scheme.basicOpen_res U1_x_TK (secToΓ sU1xTK (rectOpen ℓ) gℓ) (homOfLE hWℓ).op
    change _ = U1_x_TK.basicOpen ((U1_x_TK.presheaf.map (homOfLE hWℓ).op).hom (secToΓ sU1xTK (rectOpen ℓ) gℓ))
    rw [h1]
    apply Opens.ext; ext x; constructor
    · rintro ⟨hx1, hx2⟩; exact ⟨⟨U1_x_TK.basicOpen_le _ hx1, hx2⟩, hx1⟩
    · rintro ⟨⟨_, hx2⟩, hx1⟩; exact ⟨hx1, hx2⟩
  have hres_k : U1_x_TK.basicOpen (secToΓ sU1xTK (rectOpen k) (coordRect k ℓ * gk)) =
      U1_x_TK.basicOpen (secToΓ sU1xTK W (secRes sU1xTK hWk gk)) := by
    rw [map_mul, Scheme.basicOpen_mul, ← hrect]
    exact (Scheme.basicOpen_res U1_x_TK (secToΓ sU1xTK (rectOpen k) gk) (homOfLE hWk).op).symm
  rw [hres_ℓ, hres_k, hscale]
  change U1_x_TK.basicOpen (secToΓ sU1xTK W ((mkRectTransData k ℓ inf_le_right inf_le_left).L.1 ^ w) *
      secToΓ sU1xTK W (secRes sU1xTK hWk gk)) = _
  rw [Scheme.basicOpen_mul,
    Scheme.basicOpen_of_isUnit U1_x_TK (show IsUnit (secToΓ sU1xTK W ((mkRectTransData k ℓ inf_le_right inf_le_left).L.1 ^ w))
      from (mkRectTransData k ℓ inf_le_right inf_le_left).L.isUnit.pow w),
    inf_eq_right.mpr (U1_x_TK.basicOpen_le _)]

lemma open80_eq_basicOpen (rb : Fin 5 × Fin 16) :
    open80 rb = U1_x_TK.basicOpen
      (secToΓ sU1xTK (rectOpen (idxK rb.2))
        (fRect (idxK rb.2) rb.1.castSucc * GRect (idxK rb.2) (idxI rb.2))) := by
  dsimp only [open80]
  have h1 : open20 (rb.1, idxK rb.2) =
      U1_x_TK.basicOpen (secToΓ sU1xTK (rectOpen (idxK rb.2)) (fRect (idxK rb.2) rb.1.castSucc)) := rfl
  have h2 : π₂TH ⁻¹ᵁ cov16_TK.open_ rb.2 =
      U1_x_TK.basicOpen (secToΓ sU1xTK (rectOpen (idxK rb.2)) (GRect (idxK rb.2) (idxI rb.2))) :=
    preimage_basicOpen_gk_eq_basicOpen (idxI rb.2) (idxK rb.2)
  rw [h1, h2, ← U1_x_TK.basicOpen_mul, ← map_mul]

lemma open80_inf_rectOpen_eq_basicOpen (rb : Fin 5 × Fin 16) (k0 : Fin 4) :
    open80 rb ⊓ rectOpen k0 = U1_x_TK.basicOpen
      (secToΓ sU1xTK (rectOpen k0)
        (coordRect k0 (idxK rb.2) * fRect k0 rb.1.castSucc * GRect k0 (idxI rb.2))) := by
  let k := idxK rb.2
  have h20 : open20 (rb.1, k) ⊓ rectOpen k0 = U1_x_TK.basicOpen
      (secToΓ sU1xTK (rectOpen k0) (coordRect k0 k * fRect k0 rb.1.castSucc)) :=
    basicOpen_inf_rectOpen_eq_basicOpen k k0 (fRect k rb.1.castSucc) (fRect k0 rb.1.castSucc)
      (gysinWt rb.1.castSucc) ((mkRectTransData k0 k inf_le_right inf_le_left).f_eq rb.1.castSucc)
  have hG : (π₂TH ⁻¹ᵁ cov16_TK.open_ rb.2) ⊓ rectOpen k0 =
      U1_x_TK.basicOpen (secToΓ sU1xTK (rectOpen k0) (coordRect k0 k * GRect k0 (idxI rb.2))) := by
    have hpre : π₂TH ⁻¹ᵁ cov16_TK.open_ rb.2 =
        U1_x_TK.basicOpen (secToΓ sU1xTK (rectOpen k) (GRect k (idxI rb.2))) :=
      preimage_basicOpen_gk_eq_basicOpen (idxI rb.2) k
    rw [hpre]
    exact basicOpen_inf_rectOpen_eq_basicOpen k k0 (GRect k (idxI rb.2)) (GRect k0 (idxI rb.2))
      (6 - wt5 (idxI rb.2)) ((mkRectTransData k0 k inf_le_right inf_le_left).G_eq (idxI rb.2))
  calc open80 rb ⊓ rectOpen k0
      = (open20 (rb.1, k) ⊓ rectOpen k0) ⊓ ((π₂TH ⁻¹ᵁ cov16_TK.open_ rb.2) ⊓ rectOpen k0) := by
          apply Opens.ext; ext x
          change (x ∈ open20 (rb.1, k) ∧ x ∈ π₂TH ⁻¹ᵁ cov16_TK.open_ rb.2) ∧ x ∈ rectOpen k0 ↔
            (x ∈ open20 (rb.1, k) ∧ x ∈ rectOpen k0) ∧ (x ∈ π₂TH ⁻¹ᵁ cov16_TK.open_ rb.2 ∧ x ∈ rectOpen k0)
          tauto
    _ = U1_x_TK.basicOpen (secToΓ sU1xTK (rectOpen k0) (coordRect k0 k * fRect k0 rb.1.castSucc)) ⊓
          U1_x_TK.basicOpen (secToΓ sU1xTK (rectOpen k0) (coordRect k0 k * GRect k0 (idxI rb.2))) := by
          rw [h20, hG]
    _ = U1_x_TK.basicOpen (secToΓ sU1xTK (rectOpen k0)
          ((coordRect k0 k * fRect k0 rb.1.castSucc) * (coordRect k0 k * GRect k0 (idxI rb.2)))) := by
          rw [← U1_x_TK.basicOpen_mul, ← map_mul]
    _ = U1_x_TK.basicOpen (secToΓ sU1xTK (rectOpen k0)
          (coordRect k0 k * fRect k0 rb.1.castSucc * GRect k0 (idxI rb.2))) := by
          have hsq : coordRect k0 k * fRect k0 rb.1.castSucc * (coordRect k0 k * GRect k0 (idxI rb.2)) =
              coordRect k0 k * (coordRect k0 k * fRect k0 rb.1.castSucc * GRect k0 (idxI rb.2)) := by ring
          rw [hsq, map_mul, U1_x_TK.basicOpen_mul]
          apply Opens.ext; ext x; constructor
          · exact fun h => h.2
          · intro h
            refine ⟨?_, h⟩
            have h' : x ∈ U1_x_TK.basicOpen (secToΓ sU1xTK (rectOpen k0) (coordRect k0 k)) ⊓
                U1_x_TK.basicOpen (secToΓ sU1xTK (rectOpen k0) (fRect k0 rb.1.castSucc * GRect k0 (idxI rb.2))) := by
              rwa [← U1_x_TK.basicOpen_mul, ← map_mul, ← mul_assoc]
            exact h'.1

private lemma cov80_covers : (⨆ a : Fin 80, open80 (e80.symm a)) = ⊤ := by
    refine top_le_iff.mp fun x _ => Opens.mem_iSup.mpr ?_
    have hx16 : π₂TH x ∈ ⨆ b : Fin cov16_TK.m, cov16_TK.open_ b := by
      rw [cov16_TK.covers]; trivial
    obtain ⟨b, hb⟩ := Opens.mem_iSup.mp hx16
    let b16 : Fin 16 := b
    have hb16 : π₂TH x ∈ cov16_TK.open_ b16 := hb
    have hxrect : x ∈ rectOpen (idxK b16) := by
      rw [rectOpen_eq_preimage, ← π₂TH_eq_π₂]
      change π₂TH x ∈ tkOpen4 (idxK b16)
      rw [tkOpen4_eq_basicOpen_Z]
      exact basicOpen_gk_le_Z genericH_isHomogeneous (idxI b16) (idxK b16) hb16
    have hx20 : x ∈ ⨆ a : Fin cov20.m, cov20.open_ a := by
      rw [cov20.covers]; trivial
    obtain ⟨a, ha⟩ := Opens.mem_iSup.mp hx20
    let r := (e20.symm a).1
    let ℓ := (e20.symm a).2
    have hxr : x ∈ open20 (r, idxK b16) := by
      have ha' : x ∈ open20 (r, ℓ) := ha
      have h1 : x ∈ open20 (r, ℓ) ⊓ rectOpen (idxK b16) := ⟨ha', hxrect⟩
      have h2 := basicOpen_inf_rectOpen_eq_basicOpen ℓ (idxK b16)
        (fRect ℓ r.castSucc) (fRect (idxK b16) r.castSucc)
        (gysinWt r.castSucc) ((mkRectTransData (idxK b16) ℓ inf_le_right inf_le_left).f_eq r.castSucc)
      change x ∈ U1_x_TK.basicOpen (secToΓ sU1xTK (rectOpen ℓ) (fRect ℓ r.castSucc)) ⊓ rectOpen (idxK b16) at h1
      rw [h2, map_mul, U1_x_TK.basicOpen_mul] at h1
      exact h1.2
    refine ⟨e80 (r, b16), ?_⟩
    change x ∈ open80 (e80.symm (e80 (r, b16)))
    rw [Equiv.symm_apply_apply]
    exact ⟨hxr, hb16⟩

/-- Refinement index map `ρ80_20 : cov80 → cov20`. -/

lemma isUnit_GRect_on_cov80 {k : Fin 4} {W : U1_x_TK.Opens} (hk : W ≤ rectOpen k)
    {b : Fin 16} (hb : W ≤ π₂TH ⁻¹ᵁ cov16_TK.open_ b) :
    IsUnit (secRes sU1xTK hk (GRect k (idxI b))) := by
  let _ : GradedRing (CyclicGradRing.grade K FptSymbols.genericH) :=
    CyclicGradRing.gradedRing genericH_isHomogeneous
  let U : (THScheme genericH_isHomogeneous).Opens := cov16_TK.open_ b ⊓ tkOpen4 k
  have hU_Z : U ≤ Proj.basicOpen (CyclicGradRing.grade K FptSymbols.genericH)
      (Z_hom FptSymbols.genericH k.castSucc) := by
    rw [← tkOpen4_eq_basicOpen_Z k]; exact inf_le_right
  have hU_gk : U ≤ Proj.basicOpen (CyclicGradRing.grade K FptSymbols.genericH)
      (G_hom FptSymbols.genericH (idxI b) * Z_hom FptSymbols.genericH k.castSucc) :=
    le_basicOpen_gk_of_le genericH_isHomogeneous (idxI b) k (idxK b) inf_le_left hU_Z
  have hWU : W ≤ π₂TH ⁻¹ᵁ U := by
    change W ≤ π₂TH ⁻¹ᵁ (cov16_TK.open_ b ⊓ tkOpen4 k)
    rw [Scheme.Hom.preimage_inf]
    refine le_inf hb ?_
    change W ≤ π₂TH ⁻¹ᵁ tkOpen4 k
    rw [π₂TH_eq_π₂, ← rectOpen_eq_preimage]; exact hk
  have hmul := secPullback_GInvSec_mul_GRect (idxI b) k hU_gk hWU hk
  exact ⟨⟨_, _, by rw [mul_comm]; exact hmul, hmul⟩, rfl⟩

end FptGysinBindCup

end

theorem solution : FptGysinBindCup.GysinBindCupPullbackBundle where
  tkOpen4_eq_basicOpen_Z := FptGysinBindCup.tkOpen4_eq_basicOpen_Z
  secPullback_zSec := FptGysinBindCup.secPullback_zSec
  secPullback_GSec := FptGysinBindCup.secPullback_GSec
  secPullback_RSec := FptGysinBindCup.secPullback_RSec
  secPullback_GInvSec_mul_GRect := FptGysinBindCup.secPullback_GInvSec_mul_GRect
  deRhamMap_secPullback_PhiForm := FptGysinBindCup.deRhamMap_secPullback_PhiForm
  deRhamMap_secPullback_ThetaForm := FptGysinBindCup.deRhamMap_secPullback_ThetaForm
  open80_eq_basicOpen := FptGysinBindCup.open80_eq_basicOpen
  open80_inf_rectOpen_eq_basicOpen := FptGysinBindCup.open80_inf_rectOpen_eq_basicOpen
  cov80_covers := FptGysinBindCup.cov80_covers
  isUnit_GRect_on_cov80 := FptGysinBindCup.isUnit_GRect_on_cov80
