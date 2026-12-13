-- Prove2me | solution 1 for KLP2012.lemma3_threshold_boundary_corrected
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T16:24:49.148028+00:00
-- url     : https://prove2.me/submissions/9e4c7901-e54e-4fc6-8c46-234cf7160276

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Theorems.hex_ae.hex_29.Thm_KLP2012_lemma1
import Theorems.hex_4f.hex_19.Thm_KLP2012_lemma2
import Theorems.hex_aa.hex_10.Thm_RefractedLevy2010_Bridges_rootTiltScalesAndTails
import Theorems.hex_72.hex_3c.Thm_RefractedLevy2010_Bridges_scaleDerivativeTailFormula
import Theorems.hex_64.hex_c2.Thm_RefractedLevy2010_Bridges_scaleOriginExactWithoutStanding
import Theorems.hex_4f.hex_3d.Thm_AvramDividend_Classical_scaleDeriv_tendsto_atTop
import Theorems.hex_bc.hex_e6.Thm_KLP2012_Bridges_coerciveStrictMinimum
import Theorems.hex_44.hex_9a.Thm_KLP2012_Bridges_thresholdBoundaryComparison
import Theorems.hex_1f.hex_aa.Thm_KLP2012_Bridges_thresholdTailDerivative
import Theorems.hex_e6.hex_a3.Thm_KLP2012_Bridges_thresholdShiftedConvexity
import Theorems.hex_89.hex_d0.Thm_KLP2012_Bridges_thresholdShiftedBounds
import Theorems.hex_68.hex_8b.Thm_KLP2012_Bridges_positiveMinimizerSlope
import Theorems.hex_46.hex_87.Thm_KLP2012_Bridges_thresholdPositiveLimit
import Definitions.hex_c3.hex_38.Def_KLP2012_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open KLP2012 Kyprianou.Ch08
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (δ : ℝ) (hδ : Standing X δ)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (Wtilde : ℝ → ℝ)
    (hWtilde : IsScale (fun θ => X.ψ θ - δ*θ) q Wtilde)
    (p φ : ℝ) (hp : IsRoot X.ψ q p)
    (hφ : IsRoot (fun θ => X.ψ θ - δ*θ) q φ)
    (hcm : CompletelyMonotoneDensity X)
    (a : ℝ) (ha : IsGreatest (aMinimizers W) a) :
    IsGreatest (bMinimizers Wtilde W q δ φ) (bStar Wtilde W q δ φ) ∧
      0 ≤ bStar Wtilde W q δ φ ∧
      bStar Wtilde W q δ φ ≤ a ∧
      (0 < a → bStar Wtilde W q δ φ < a) ∧
      (∀ b : ℝ, 0 ≤ b → b < bStar Wtilde W q δ φ →
        hFunction Wtilde W q δ φ (bStar Wtilde W q δ φ) <
          hFunction Wtilde W q δ φ b) ∧
      (∀ b : ℝ, bStar Wtilde W q δ φ < b →
        hFunction Wtilde W q δ φ (bStar Wtilde W q δ φ) <
          hFunction Wtilde W q δ φ b) ∧
      (∀ b > (0 : ℝ),
        deriv (fun y => hFunction Wtilde W q δ φ y) b =
          φ * (hFunction Wtilde W q δ φ b - deriv W b)) ∧
      (bStar Wtilde W q δ φ > 0 ↔
        ((0 < X.σ ∧ φ < 2*δ/X.σ ^ 2) ∨
         (X.σ = 0 ∧ X.ν (Iio (0 : ℝ)) < ⊤ ∧
           φ < δ*((X.ν (Iio (0 : ℝ))).toReal+q) /
             (X.drift*(X.drift-δ))) ∨
         (X.σ = 0 ∧ X.ν (Iio (0 : ℝ)) = ⊤))) := by
  classical
  let G := deriv W
  let H := hFunction Wtilde W q δ φ
  let B := bStar Wtilde W q δ φ
  have ha0 : 0≤a := ha.1.1
  have haS : aStar W=a := ha.csSup_eq
  obtain ⟨p0,hpφ,_,_,hI,hDen,_⟩ :=
    RefractedLevy2010.Bridges.rootTiltScalesAndTails X δ 0 q hδ le_rfl hq W Wtilde hW hWtilde p φ hp hφ
  have hφ0 := p0.trans hpφ
  obtain ⟨_,hg0,hLog,_,_,hGinc⟩ := KLP2012.lemma2 X hX q hq W hW hcm p hp
  rw [haS] at hGinc
  have hGstrict : StrictConvexOn ℝ (Ioi 0) G := by
    refine ⟨convex_Ioi 0,?_⟩
    intro x hx y hy hxy c d hc hd hcd
    have hxy0 : c • x + d • y ∈ Ioi (0:ℝ) := (convex_Ioi 0) hx hy hc.le hd.le hcd
    calc
      G (c • x+d • y) = Real.exp (Real.log (deriv W (c • x+d • y))) := (Real.exp_log (hg0 _ hxy0)).symm
      _ < Real.exp (c • Real.log (deriv W x)+d • Real.log (deriv W y)) :=
        Real.exp_lt_exp.mpr (hLog.2 hx hy hxy hc hd hcd)
      _ ≤ c • Real.exp (Real.log (deriv W x))+d • Real.exp (Real.log (deriv W y)) :=
        convexOn_exp.2 trivial trivial hc.le hd.le hcd
      _ = _ := by rw [Real.exp_log (hg0 x hx),Real.exp_log (hg0 y hy)]
  have hcG : ContinuousOn G (Ioi 0) :=
    hGstrict.convexOn.continuousOn isOpen_Ioi
  have hGinf : Tendsto G atTop atTop := scaleDeriv_tendsto_atTop X hX q hq W hW
  obtain ⟨hcH,hdH⟩ := KLP2012.Bridges.thresholdTailDerivative G φ hcG hI
  have hHstrict : StrictConvexOn ℝ (Ici 0) H :=
    KLP2012.Bridges.thresholdShiftedConvexity G φ hφ0 hGstrict hI
  obtain ⟨hAbove,hHinf⟩ := KLP2012.Bridges.thresholdShiftedBounds G φ a hφ0 ha0 (fun x hx y _ hxy=>hGinc x y hx hxy) hGinf hI
  obtain ⟨hBest,hB0,hUnique⟩ := KLP2012.Bridges.coerciveStrictMinimum H hcH hHstrict hHinf
  have hBM : ∀ x≥0,H B≤H x := hBest.1.2
  have ⟨hBa,hBas⟩ := KLP2012.Bridges.thresholdBoundaryComparison G H φ a B hφ0 ha0 hB0 hBM hdH
    (fun x _ hx=>hAbove x hx)
  obtain ⟨hSign,hMono⟩ := KLP2012.Bridges.positiveMinimizerSlope H B hB0 hcH hHstrict.convexOn
    (fun x hx=>(hdH x hx).differentiableAt) hBM hUnique
  obtain ⟨hFinite,hInfinite⟩ := KLP2012.Bridges.thresholdPositiveLimit G H φ B hφ0
    (hcH 0 (mem_Ici.mpr le_rfl)) (fun x hx=>(hdH x hx).deriv) hMono hSign
  have hX0 : ¬(X.BoundedVariation ∧ X.drift≤0) := fun h=>hX.1 ⟨h.1,Or.inl h.2⟩
  have hW0 := RefractedLevy2010.Bridges.scaleOriginExactWithoutStanding X hX0 q hq.le W hW
  have hR : X.ψ φ-q=δ*φ := by have HH := hφ.1.2; change X.ψ φ-δ*φ=q at HH; linarith
  have hQ : q<X.ψ φ := by linarith only [hR,mul_pos hδ.1 hφ0]
  have hLP := hW.2.2.2.2 φ hφ0.le hQ
  have hwI : IntegrableOn (fun u=>Real.exp (-φ*u)*W u) (Ioi 0) := by
    simpa only [neg_mul] using hLP.1
  have hHW : H 0=φ*(δ⁻¹-W 0) := by
    have hd := (RefractedLevy2010.Bridges.scaleDerivativeTailFormula X hX0 q hq.le W hW 0 φ le_rfl hφ0 hwI).2
    have HLP : RefractedLevy2010.tailLaplace W φ 0=(δ*φ)⁻¹ := by
      simpa only [RefractedLevy2010.tailLaplace,neg_mul,hR] using hLP.2
    rw [HLP,mul_zero,Real.exp_zero,one_mul] at hd
    change φ*Real.exp (φ*0)*RefractedLevy2010.tailLaplace (deriv W) φ 0=_
    rw [mul_zero,Real.exp_zero,mul_one,hd]
    have hProd : φ*(δ*φ)⁻¹=δ⁻¹ := by field_simp [hδ.1.ne',hφ0.ne']
    rw [hProd]
  obtain ⟨_,hGσ,hGf,hGi⟩ := KLP2012.lemma1 X hX q hq.le W hW
  refine ⟨hBest,hB0,hBa,hBas,fun b hb hlt=>hUnique b hb (ne_of_lt hlt),
    fun b hlt=>hUnique b (hB0.trans hlt.le) (ne_of_gt hlt),fun b hb=>(hdH b hb).deriv,?_⟩
  change (0<B ↔ _)
  by_cases hs : 0<X.σ
  · have hBV : ¬X.BoundedVariation := fun h=>hs.ne' h.1
    rw [if_neg hBV] at hW0
    have hh := hFinite _ (hGσ hs)
    rw [hHW,hW0,sub_zero,← div_eq_mul_inv] at hh
    rw [hh]
    simp only [hs,true_and,hs.ne',false_and,or_false]
    have H' : 2*δ/X.σ^2=(2/X.σ^2)*δ := by ring
    rw [H']
    exact div_lt_iff₀ hδ.1
  · have hσ : X.σ=0 := le_antisymm (le_of_not_gt hs) X.σ_nonneg
    by_cases hF : X.ν (Iio (0:ℝ))<⊤
    · have hBV : X.BoundedVariation := by
        refine ⟨hσ,?_⟩
        calc
          (∫⁻ y in Ioo (-1:ℝ) 0,ENNReal.ofReal |y| ∂X.ν) ≤
              ∫⁻ _ in Ioo (-1:ℝ) 0,(1:ℝ≥0∞) ∂X.ν := by
            apply lintegral_mono_ae
            filter_upwards [ae_restrict_mem measurableSet_Ioo (μ := X.ν)] with y hy
            rw [← ENNReal.ofReal_one,abs_of_neg hy.2]
            exact ENNReal.ofReal_le_ofReal (by linarith [hy.1])
          _ = X.ν (Ioo (-1:ℝ) 0) := by simp
          _ ≤ X.ν (Iio (0:ℝ)) := measure_mono Ioo_subset_Iio_self
          _ < ⊤ := hF
      have hd0 := hδ.1.trans (hδ.2 hBV)
      have hdd := sub_pos.mpr (hδ.2 hBV)
      rw [if_pos hBV] at hW0
      have hh := hFinite _ (hGf hσ hF)
      rw [hHW,hW0] at hh
      rw [hh]
      simp only [hs,false_and,false_or,hσ,true_and,hF.not_ge,not_false_eq_true]
      have H' : δ⁻¹-X.drift⁻¹=(X.drift-δ)/(δ*X.drift) := by
        field_simp [hδ.1.ne',hd0.ne']
      rw [H']
      have nd : 0<δ*X.drift := mul_pos hδ.1 hd0
      have nd' : 0<X.drift*(X.drift-δ) := mul_pos hd0 hdd
      have ec : φ*((X.drift-δ)/(δ*X.drift)) < ((X.ν (Iio 0)).toReal+q)/X.drift^2 ↔
          φ*(X.drift*(X.drift-δ)) < δ*((X.ν (Iio 0)).toReal+q) := by
        rw [← mul_div_assoc, div_lt_div_iff₀ nd (sq_pos_of_pos hd0)]
        constructor <;> intro hh
        · have hh' : X.drift*(φ*(X.drift*(X.drift-δ)))<
            X.drift*(δ*((X.ν (Iio 0)).toReal+q)) := by nlinarith only [hh]
          exact lt_of_mul_lt_mul_left hh' hd0.le
        · nlinarith only [mul_lt_mul_of_pos_left hh hd0]
      have htop : X.ν (Iio (0:ℝ))≠⊤ := hF.ne
      simpa [hσ,hF,htop] using ec.trans (lt_div_iff₀ nd').symm
    · have ht : X.ν (Iio (0:ℝ))=⊤ := top_unique (le_of_not_gt hF)
      simpa [hσ,ht] using (hInfinite (hGi hσ ht) : 0<B)
