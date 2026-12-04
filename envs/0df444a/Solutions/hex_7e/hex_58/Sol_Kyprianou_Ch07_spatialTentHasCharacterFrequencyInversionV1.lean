-- Prove2me | solution 1 for Kyprianou.Ch07.spatialTentHasCharacterFrequencyInversionV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T19:40:36.007672+00:00
-- url     : https://prove2.me/submissions/b03175a3-9733-40b5-b798-1917c926c2ca

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Theorems.hex_ca.hex_8c.Thm_Kyprianou_Ch07_cosineIntegralOfTentWindowV1
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic
open MeasureTheory Filter Set
open scoped Topology FourierTransform ENNReal
set_option autoImplicit false

theorem solution (a : ℝ) (ha : 0 < a) :
    ∃ g : ℝ → ℝ, Continuous g ∧ Integrable g ∧ (∀ θ, 0 ≤ g θ) ∧ 0 < g 0 ∧
      ∀ x : ℝ, ((max 0 (a-|x|):ℝ):ℂ) =
        ∫ θ : ℝ, Complex.exp ((θ*x:ℝ)*Complex.I)*(g θ:ℂ) := by
  have realSpatialTentFourierFormulaV1 (a : ℝ) (ha : 0 ≤ a) (w : ℝ) :
      FourierTransform.fourier (fun t : ℝ => ((max 0 (a - |t|) : ℝ):ℂ)) w =
        ((if w = 0 then a^2 else 2*(1-Real.cos (2*Real.pi*a*w))/(2*Real.pi*w)^2 : ℝ):ℂ) := by
    let x := -2*Real.pi*w
    have hx0 : x=0 ↔ w=0 := by dsimp [x]; simp [Real.pi_ne_zero]
    let H (t : ℝ) := Complex.exp ((t*x:ℝ)*Complex.I) * ((max 0 (a-|t|):ℝ):ℂ)
    have hH : Continuous H := by dsimp [H]; fun_prop
    have hrepr : FourierTransform.fourier (fun t : ℝ => ((max 0 (a-|t|):ℝ):ℂ)) w = ∫ t, H t := by
      rw [Real.fourier_eq']
      apply integral_congr_ae
      exact Eventually.of_forall fun t => by
        dsimp only [H,x]
        rw [smul_eq_mul,Real.inner_apply]
        congr 2 <;> push_cast <;> ring
    rw [hrepr]
    have hS : Function.support H ⊆ Icc (-a) a := by
      intro t ht
      by_contra hn
      have hn' : a ≤ |t| := (le_of_not_ge fun h => hn (abs_le.mp h))
      exact ht (by simp [H,max_eq_left (sub_nonpos.mpr hn')])
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc (-a) a) (fun t ht => by by_contra h; exact ht (hS h))]
    have hI : IntegrableOn H (Icc (-a) a) := hH.continuousOn.integrableOn_compact isCompact_Icc
    apply Complex.ext
    · have he : (∫ t in Icc (-a) a, (H t).re) = (∫ t in Icc (-a) a, H t).re := integral_re hI
      rw [← he]
      have hRe : (∫ t in Icc (-a) a, (H t).re) = ∫ t in Icc (-a) a, (a-|t|)*Real.cos (t*x) := by
        apply setIntegral_congr_fun measurableSet_Icc
        intro t ht
        simp [H,max_eq_right (sub_nonneg.mpr (abs_le.mpr ht)),Complex.exp_re,mul_comm]
      rw [hRe,Kyprianou.Ch07.cosineIntegralOfTentWindowV1 a x ha]
      simp only [Complex.ofReal_re]
      by_cases h : w = 0
      · simp [h,x]
      · rw [if_neg h,if_neg (hx0.not.mpr h)]
        rw [show a*x = -(2*Real.pi*a*w) by dsimp [x]; ring,Real.cos_neg]
        rw [show x^2 = (2*Real.pi*w)^2 by dsimp [x]; ring]
    · have he : (∫ t in Icc (-a) a, (H t).im) = (∫ t in Icc (-a) a, H t).im := integral_im hI
      rw [← he, Complex.ofReal_im]
      let J (t : ℝ) := (H t).im
      have hJ : Continuous J := Complex.continuous_im.comp hH
      have hodd (t : ℝ) : J (-t) = -J t := by simp [J,H,Complex.exp_im,neg_mul,Real.sin_neg]
      change (∫ t in Icc (-a) a, J t) = 0
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -a ≤ a),
        ← intervalIntegral.integral_add_adjacent_intervals (hJ.intervalIntegrable (-a) 0) (hJ.intervalIntegrable 0 a)]
      have hh := intervalIntegral.integral_comp_neg (a := (0:ℝ)) (b := a) J
      have he : (∫ t in (-a)..(0:ℝ), J t) = -(∫ t in (0:ℝ)..a, J t) := by
        simpa only [neg_zero,hodd,intervalIntegral.integral_neg] using hh.symm
      rw [he,neg_add_cancel]
  have spatialTentHasNonnegativeFourierInversionV1 (a : ℝ) (ha : 0 < a) :
      ∃ g : ℝ → ℝ, Continuous g ∧ Integrable g ∧ (∀ w, 0 ≤ g w) ∧ g 0 = a^2 ∧
        ∀ x : ℝ, ((max 0 (a-|x|):ℝ):ℂ) =
          ∫ w : ℝ, Complex.exp ((2*Real.pi*w*x:ℝ)*Complex.I)*(g w:ℂ) := by
    let f (t : ℝ) : ℂ := ((max 0 (a-|t|):ℝ):ℂ)
    let g (t : ℝ) : ℝ := a^2*Real.sinc (Real.pi*a*t)^2
    have hf : Continuous f := by dsimp [f]; fun_prop
    have hfs : Function.support f ⊆ Icc (-a) a := by
      intro t ht
      by_contra hn
      have h := le_of_not_ge fun h : |t| ≤ a => hn (abs_le.mp h)
      exact ht (by simp [f,max_eq_left (sub_nonpos.mpr h)])
    have hfI : Integrable f :=
      hf.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact isCompact_Icc hfs)
    have hg : Continuous g := by
      apply continuous_const.mul
      exact (Real.continuous_sinc.comp (by fun_prop)).pow 2
    have hg0 (w : ℝ) : 0 ≤ g w := by dsimp [g]; positivity
    have hgEq (w : ℝ) : FourierTransform.fourier f w = (g w:ℂ) := by
      rw [realSpatialTentFourierFormulaV1 a ha.le w]
      apply Complex.ofReal_injective.eq_iff.mpr
      by_cases h : w=0
      · simp [h,g]
      have hcos : 1-Real.cos (2*Real.pi*a*w) = 2*Real.sin (Real.pi*a*w)^2 := by
        rw [show 2*Real.pi*a*w = 2*(Real.pi*a*w) from by ring, Real.cos_two_mul]
        linarith [Real.sin_sq_add_cos_sq (Real.pi*a*w)]
      have h' : Real.pi*a*w ≠ 0 := mul_ne_zero (mul_ne_zero Real.pi_ne_zero ha.ne') h
      simp only [if_neg h,hcos,g,Real.sinc_of_ne_zero h']
      field_simp [Real.pi_ne_zero,ha.ne',h] <;> ring
    have K : 0 < max (2*a^2) (2/Real.pi^2) := (by positivity : 0 < 2*a^2).trans_le (le_max_left _ _)
    have hMaj : Integrable (fun w : ℝ => max (2*a^2) (2/Real.pi^2) * (1+w^2)⁻¹) := by
      apply Integrable.const_mul
      have hi := integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume) (r := 2) (by norm_num)
      apply hi.congr
      exact Eventually.of_forall fun w => by
        change (1+‖w‖^2)^(-(2:ℝ)/2) = (1+w^2)⁻¹
        rw [show -(2:ℝ)/2 = -(1:ℝ) by norm_num,Real.rpow_neg_one,Real.norm_eq_abs,sq_abs]
    have hbound (w : ℝ) : g w ≤ max (2*a^2) (2/Real.pi^2) * (1+w^2)⁻¹ := by
      rw [← div_eq_mul_inv]
      apply (le_div_iff₀ (by positivity)).mpr
      by_cases h : |w| ≤ 1
      · have h1 : g w ≤ a^2 := by
          apply mul_le_of_le_one_right (sq_nonneg a)
          have hk := pow_le_pow_left₀ (abs_nonneg (Real.sinc (Real.pi*a*w)))
            (Real.abs_sinc_le_one (Real.pi*a*w)) 2
          simpa only [sq_abs,one_pow] using hk
        have h2 : w^2 ≤ 1 := by simpa only [sq_abs,one_pow] using (pow_le_pow_left₀ (abs_nonneg w) h 2)
        have h3 : 1+w^2 ≤ 2 := by linarith
        calc
          _ ≤ a^2*2 := mul_le_mul h1 h3 (by positivity) (sq_nonneg a)
          _ = 2*a^2 := by ring
          _ ≤ _ := le_max_left _ _
      · have hw : w ≠ 0 := by intro he; exact h (by simp [he])
        have hlarge : 1 ≤ w^2 := by
          simpa only [sq_abs,one_pow] using (pow_le_pow_left₀ zero_le_one (le_of_not_ge h) 2)
        have hwq : 0 < w^2 := sq_pos_of_ne_zero hw
        have h' : Real.pi*a*w ≠ 0 := mul_ne_zero (mul_ne_zero Real.pi_ne_zero ha.ne') hw
        have hSin : Real.sin (Real.pi*a*w)^2 ≤ 1 := by
          simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _)
            (Real.abs_sin_le_one (Real.pi*a*w)) 2
        have h1 : g w*w^2 ≤ (Real.pi^2)⁻¹ := by
          have he : g w*w^2 = Real.sin (Real.pi*a*w)^2/Real.pi^2 := by
            dsimp [g]
            rw [Real.sinc_of_ne_zero h']
            field_simp [Real.pi_ne_zero,ha.ne',hw] <;> ring
          rw [he,← one_div]
          exact div_le_div_of_nonneg_right hSin (sq_nonneg _)
        have h2 : g w*(1+w^2) ≤ 2*(Real.pi^2)⁻¹ := calc
          _ ≤ g w*(2*w^2) := mul_le_mul_of_nonneg_left (by linarith) (hg0 w)
          _ ≤ _ := by linarith
        calc
          _ ≤ 2*(Real.pi^2)⁻¹ := h2
          _ = 2/Real.pi^2 := (div_eq_mul_inv _ _).symm
          _ ≤ _ := le_max_right _ _ 
    have hgI : Integrable g := hMaj.mono' hg.aestronglyMeasurable (Eventually.of_forall fun w => by
      rw [Real.norm_of_nonneg (hg0 w)]
      exact hbound w)
    have hFourierI : Integrable (FourierTransform.fourier f) := by
      have hgC : Integrable (fun w : ℝ => (g w:ℂ)) := Complex.ofRealCLM.integrable_comp hgI
      exact hgC.congr (Eventually.of_forall fun w => (hgEq w).symm)
    refine ⟨g,hg,hgI,hg0,by simp [g],?_⟩
    intro x
    have hx := hfI.fourierInv_fourier_eq hFourierI hf.continuousAt (v := x)
    rw [Real.fourierInv_eq'] at hx
    change f x = _
    rw [← hx]
    apply integral_congr_ae
    exact Eventually.of_forall fun w => by dsimp only; rw [hgEq,Real.inner_apply,smul_eq_mul] <;> congr 2 <;> push_cast <;> ring

  obtain ⟨f,hf,hfi,hf0,hf1,hInv⟩ := spatialTentHasNonnegativeFourierInversionV1 a ha
  let k := 2*Real.pi
  have hk : 0 < k := mul_pos (by norm_num) Real.pi_pos
  let v (t : ℝ) := f (k⁻¹*t)
  let g (t : ℝ) := k⁻¹*v t
  have hv : Continuous v := hf.comp (continuous_const.mul continuous_id)
  have hg : Continuous g := continuous_const.mul hv
  have hK : Measurable (fun t : ℝ => k*t) := measurable_const.mul measurable_id
  have hmap : (volume : Measure ℝ).map (fun t => k*t) = ENNReal.ofReal (k⁻¹) • volume := by
    rw [Real.map_volume_mul_left hk.ne',abs_of_pos (inv_pos.mpr hk)]
  have hCancel (t : ℝ) : k⁻¹*(k*t) = t := inv_mul_cancel_left₀ hk.ne' _
  have hvm : Integrable v ((volume : Measure ℝ).map (fun t => k*t)) := by
    apply (integrable_map_measure hv.aestronglyMeasurable hK.aemeasurable).mpr
    exact hfi.congr (Eventually.of_forall fun t => by simp only [Function.comp_def,v,hCancel])
  rw [hmap] at hvm
  have hvI : Integrable v := (integrable_smul_measure (ENNReal.ofReal_pos.mpr (inv_pos.mpr hk)).ne'
    ENNReal.ofReal_ne_top).mp hvm
  refine ⟨g,hg,hvI.const_mul _,fun t => mul_nonneg (inv_nonneg.mpr hk.le) (hf0 _),?_,?_⟩
  · simp only [g,v,mul_zero,hf1]; positivity
  · intro x
    let F (t : ℝ) := Complex.exp ((t*x:ℝ)*Complex.I)*(v t:ℂ)
    have hF : Continuous F := by dsimp [F]; fun_prop
    rw [hInv]
    have he : (∫ t, F t ∂(volume : Measure ℝ).map (fun t => k*t)) =
        ∫ t, Complex.exp ((2*Real.pi*t*x:ℝ)*Complex.I)*(f t:ℂ) := by
      rw [integral_map hK.aemeasurable hF.aestronglyMeasurable]
      apply integral_congr_ae
      exact Eventually.of_forall fun t => by dsimp only [F,v]; rw [hCancel]
    rw [← he,hmap,integral_smul_measure,ENNReal.toReal_ofReal (inv_nonneg.mpr hk.le),
      Complex.real_smul,← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun t => by dsimp only [F,g]; push_cast; ring

