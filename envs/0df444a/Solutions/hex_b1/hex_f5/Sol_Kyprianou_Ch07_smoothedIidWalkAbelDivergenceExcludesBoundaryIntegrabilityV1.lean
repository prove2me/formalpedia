-- Prove2me | solution 1 for Kyprianou.Ch07.smoothedIidWalkAbelDivergenceExcludesBoundaryIntegrabilityV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T21:12:31.685825+00:00
-- url     : https://prove2.me/submissions/96b69043-033d-42d2-a7eb-ede35d5d69d6

import Theorems.hex_13.hex_25.Thm_Kyprianou_Ch07_realWalkCharacteristicQuadraticLowerBoundV1
import Theorems.hex_7e.hex_58.Thm_Kyprianou_Ch07_spatialTentHasCharacterFrequencyInversionV1
import Theorems.hex_43.hex_77.Thm_Kyprianou_Ch07_localBoundaryReciprocalIntegrableAgainstSpectralWeightV1
import Theorems.hex_ed.hex_b0.Thm_Kyprianou_Ch07_abelMassDivergenceTransfersToPositiveSpectralDensityV1
import Theorems.hex_03.hex_f2.Thm_Kyprianou_Ch07_discountedIidSpatialRewardEqualsFourierResolventV1
import Theorems.hex_f7.hex_be.Thm_Kyprianou_Ch07_spectralPotentialBoundedCompactIncrementsV1
import Theorems.hex_0e.hex_19.Thm_Kyprianou_Ch07_weightedCosineDifferencesEventuallyUniformlyBoundedV1
import Theorems.hex_7f.hex_6a.Thm_Kyprianou_Ch07_iidCompactTestFirstEntryForcesSymmetricDivergenceV1
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic
open Filter Set MeasureTheory
open scoped Topology
set_option autoImplicit false

theorem solution
    (N : Measure ℝ) [IsProbabilityMeasure N]
    (hgap : ∀ η : ℝ, 0 < η → ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧
      ∀ θ : ℝ, η ≤ |θ| → ‖charFun N θ‖ ≤ q)
    (δ : ℝ) (hδ : 0 < δ) (r : ℕ → ℝ) (hr : ∀ n, 1/2 ≤ r n ∧ r n < 1)
    (hrt : Tendsto r atTop (𝓝 1))
    (hD : Tendsto (fun n => ∫ θ in Icc (-δ) δ,
      (δ-|θ|)*((1-(r n:ℂ)*charFun N θ)⁻¹).re) atTop atTop) :
    ¬ IntegrableOn (fun θ => ((1-charFun N θ)⁻¹).re) (Ioo (-δ) δ) volume := by
  have inverseDiscountedCharacteristicNormBoundV1 (z : ℂ) (r q : ℝ)
      (hr : 0 ≤ r) (hq : ‖z‖ ≤ q) (hq' : r*q < 1) :
      ‖(1-(r:ℂ)*z)⁻¹‖ ≤ (1-r*q)⁻¹ := by
    have h : (1-r*q) ≤ (1-(r:ℂ)*z).re := by
      simp only [Complex.sub_re,Complex.one_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
      have hz := mul_le_mul_of_nonneg_left ((Complex.re_le_norm z).trans hq) hr
      linarith
    rw [norm_inv]
    exact inv_anti₀ (sub_pos.mpr hq') (h.trans (Complex.re_le_norm _))

  have spatialFourierDiscountedReciprocalIntegrableV1
      (M : Measure ℝ) [IsProbabilityMeasure M] (g : ℝ → ℝ) (hg : Continuous g) (hIg : Integrable g)
      (r x : ℝ) (hr0 : 0 ≤ r) (hr : r < 1) :
      Integrable (fun θ : ℝ => Complex.exp ((θ*x:ℝ)*Complex.I)*(g θ:ℂ)*
        (1-(r:ℂ)*charFun M θ)⁻¹) := by
    refine (hIg.norm.const_mul (1-r)⁻¹).mono' ?_ ?_
    · have hG : Measurable (fun θ : ℝ => (1-(r:ℂ)*charFun M θ)⁻¹) :=
        (measurable_const.sub (measurable_const.mul measurable_charFun)).inv
      exact (((by fun_prop : Measurable (fun θ : ℝ => Complex.exp ((θ*x:ℝ)*Complex.I)*(g θ:ℂ)))).mul hG).aestronglyMeasurable
    exact Eventually.of_forall fun θ => by
      rw [norm_mul,norm_mul,Complex.norm_real]
      have hp : ‖Complex.exp ((θ*x:ℝ)*Complex.I)‖=1 := by simp [Complex.norm_exp]
      rw [hp,one_mul,mul_comm ((1-r)⁻¹)]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact (inverseDiscountedCharacteristicNormBoundV1 (charFun M θ) r 1 hr0 (norm_charFun_le_one _)
        (by simpa only [mul_one] using hr)).trans_eq (by simp)


  have spectralResolventSymmetricDifferenceIdentityV1
      (M : Measure ℝ) [IsProbabilityMeasure M] (g : ℝ → ℝ) (hg : Continuous g) (hIg : Integrable g)
      (r y : ℝ) (hr0 : 0 ≤ r) (hr : r < 1) :
      let H (u : ℝ) := (∫ θ, Complex.exp ((θ*u:ℝ)*Complex.I)*(g θ:ℂ)*
        (1-(r:ℂ)*charFun M θ)⁻¹).re
      2*H 0-H y-H (-y) = 2*(∫ θ, g θ*(1-Real.cos (θ*y))*((1-(r:ℂ)*charFun M θ)⁻¹).re) := by
    let F (u θ : ℝ) := Complex.exp ((θ*u:ℝ)*Complex.I)*(g θ:ℂ)*(1-(r:ℂ)*charFun M θ)⁻¹
    have hF (u : ℝ) : Integrable (F u) := spatialFourierDiscountedReciprocalIntegrableV1 M g hg hIg r u hr0 hr
    let T (θ : ℝ) := 2*F 0 θ-F y θ-F (-y) θ
    have hT : Integrable T := (((hF 0).const_mul (2:ℂ)).sub (hF y)).sub (hF (-y))
    have he : (∫ θ, T θ) = 2*(∫ θ, F 0 θ)-(∫ θ, F y θ)-(∫ θ, F (-y) θ) := by
      have h1 := integral_sub (f := fun t : ℝ => (2:ℂ)*F 0 t) (g := F y)
        ((hF 0).const_mul (2:ℂ)) (hF y)
      have h2 := integral_sub (f := fun t : ℝ => (2:ℂ)*F 0 t-F y t) (g := F (-y))
        (((hF 0).const_mul (2:ℂ)).sub (hF y)) (hF (-y))
      simp only [Pi.sub_apply,integral_const_mul] at h1 h2
      exact h2.trans (congrArg (fun z => z-(∫ θ,F (-y) θ)) h1)
    have hCos (θ : ℝ) : T θ =
        ((2*g θ*(1-Real.cos (θ*y)):ℝ):ℂ)*(1-(r:ℂ)*charFun M θ)⁻¹ := by
      have hNeg : ((θ*(-y):ℝ):ℂ)*Complex.I = ((-(θ*y):ℝ):ℂ)*Complex.I := by push_cast; ring
      dsimp only [T,F]
      rw [hNeg]
      simp only [mul_zero,Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_mul,
        Complex.exp_mul_I,Complex.ofReal_neg,Complex.cos_neg,Complex.sin_neg,
        ← Complex.ofReal_cos,← Complex.ofReal_sin]
      push_cast
      ring
    have he' : (∫ θ, (T θ).re) = (∫ θ, T θ).re := integral_re hT
    have hR : (∫ θ, (T θ).re) =
        2*(∫ θ, g θ*(1-Real.cos (θ*y))*((1-(r:ℂ)*charFun M θ)⁻¹).re) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact Eventually.of_forall fun θ => by
        dsimp only
        rw [hCos,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
        ring
    change 2*(∫ θ, F 0 θ).re-(∫ θ, F y θ).re-(∫ θ, F (-y) θ).re = _
    rw [← hR,he',he]
    norm_num [Complex.mul_re,Complex.sub_re]

  intro hInt
  have hN0 : N ≠ Measure.dirac 0 := by
    intro he
    obtain ⟨q,hq0,hq,hqU⟩ := hgap 1 (by norm_num)
    have h := hqU 1 (by norm_num)
    rw [he,charFun_apply_real] at h
    have h1 : ‖∫ x : ℝ, Complex.exp (((1:ℝ):ℂ)*(x:ℂ)*Complex.I) ∂Measure.dirac 0‖ = 1 := by simp
    exact (not_le_of_gt hq) (h1 ▸ h)
  obtain ⟨ε,c,hε,hc,hQ⟩ := Kyprianou.Ch07.realWalkCharacteristicQuadraticLowerBoundV1 N hN0
  let ρ := min δ ε
  have hρ : 0 < ρ := lt_min hδ hε
  have hρδ : ρ ≤ δ := min_le_left _ _
  have hρε : ρ ≤ ε := min_le_right _ _
  have hSmall (θ : ℝ) (hθ : |θ|<ρ) : c*θ^2 ≤ 1-(charFun N θ).re :=
    hQ θ (hθ.trans_le hρε)
  obtain ⟨q,hq0,hq,hFar⟩ := hgap ρ hρ
  obtain ⟨g,hg,hgI,hg0,hgP,hgInversion⟩ := Kyprianou.Ch07.spatialTentHasCharacterFrequencyInversionV1 1 (by norm_num)
  let f (t : ℝ) := max 0 (1-|t|)
  have hf : Continuous f := continuous_const.max (continuous_const.sub continuous_abs)
  have hfB (t : ℝ) : 0 ≤ f t ∧ f t ≤ 1 := ⟨le_max_left _ _,max_le (by norm_num) (sub_le_self _ (abs_nonneg _))⟩
  have hfS (t : ℝ) (ht : t ∉ Icc (-1) 1) : f t = 0 := by
    dsimp only [f]
    rw [max_eq_left]
    exact sub_nonpos.mpr (le_of_not_ge fun h => ht (abs_le.mp h))
  have hLoc : IntegrableOn (fun θ => ((1-charFun N θ)⁻¹).re) (Ioo (-ρ) ρ) volume :=
    hInt.mono_set (fun θ hθ => abs_lt.mp ((abs_lt.mpr hθ).trans_le hρδ))
  have hBR := Kyprianou.Ch07.localBoundaryReciprocalIntegrableAgainstSpectralWeightV1 N g hg hgI hg0 ρ q hρ hq0 hq hFar hLoc
  let G (r z : ℝ) :=
    ∑' n : ℕ, r ^ n * ∫ v : Fin n → ℝ, f (z+∑ i,v i) ∂(Measure.pi fun _ => N)
  have hRep (r' : ℝ) (hr' : 1/2 ≤ r') (hr₁ : r' < 1) (x : ℝ) :
      G r' x =
        (∫ θ, Complex.exp ((θ*x:ℝ)*Complex.I)*(g θ:ℂ)*(1-(r':ℂ)*charFun N θ)⁻¹).re :=
    Kyprianou.Ch07.discountedIidSpatialRewardEqualsFourierResolventV1 N f g hf hg hgI 1 (by norm_num)
      (fun z => by rw [abs_of_nonneg (hfB _).1]; exact (hfB _).2) hgInversion r' x
      (by linarith) hr₁
  have hr0 (n : ℕ) : 0 ≤ r n := by linarith [(hr n).1]
  have hOrigin (n : ℕ) :
      G (r n) 0 = ∫ θ, g θ*((1-(r n:ℂ)*charFun N θ)⁻¹).re := by
    rw [hRep (r n) (hr n).1 (hr n).2 0]
    have hi := spatialFourierDiscountedReciprocalIntegrableV1 N g hg hgI (r n) 0 (hr0 n) (hr n).2
    have hi' : (∫ θ, (Complex.exp ((θ*0:ℝ)*Complex.I)*(g θ:ℂ)*
        (1-(r n:ℂ)*charFun N θ)⁻¹).re) = (∫ θ, Complex.exp ((θ*0:ℝ)*Complex.I)*
          (g θ:ℂ)*(1-(r n:ℂ)*charFun N θ)⁻¹).re := integral_re hi
    rw [← hi']
    simp only [mul_zero,Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_mul,
      Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  have hG0 : Tendsto (fun n => G (r n) 0) atTop atTop := by
    simpa only [hOrigin] using Kyprianou.Ch07.abelMassDivergenceTransfersToPositiveSpectralDensityV1
      N g hg hgI hg0 hgP hgap δ hδ r (fun n => ⟨hr0 n,(hr n).2⟩) hD
  have hInc (K : ℝ) (hK : 0 ≤ K) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ n x h, |h| ≤ K → |G (r n) (x+h)-G (r n) x| ≤ C := by
    obtain ⟨C,hC,h⟩ := Kyprianou.Ch07.spectralPotentialBoundedCompactIncrementsV1
      N g hg hgI hg0 ρ c q hρ hc hq0 hq hSmall hFar hBR G hRep K hK
    exact ⟨C,hC,fun n => h (r n) (hr n).1 (hr n).2⟩
  obtain ⟨C,hC⟩ := Kyprianou.Ch07.weightedCosineDifferencesEventuallyUniformlyBoundedV1
    N g hg hgI hg0 ρ c q hρ hc hq0 hq hSmall hFar hBR r hr hrt
  obtain ⟨j,hj⟩ := Kyprianou.Ch07.iidCompactTestFirstEntryForcesSymmetricDivergenceV1 N 1 1
    (by norm_num) (by norm_num) f hf.measurable hfB hfS r hr hrt hG0 hInc (2*C)
  have hID (n : ℕ) : 2*G (r n) 0-G (r n) (j:ℝ)-G (r n) (-(j:ℝ)) =
      2*(∫ θ, g θ*(1-Real.cos (θ*(j:ℝ)))*((1-(r n:ℂ)*charFun N θ)⁻¹).re) := by
    simp only [hRep (r n) (hr n).1 (hr n).2]
    exact spectralResolventSymmetricDifferenceIdentityV1 N g hg hgI (r n) (j:ℝ) (hr0 n) (hr n).2
  obtain ⟨n,hn,hn'⟩ := (hj.and (hC (j:ℝ))).exists
  change 2*C < 2*G (r n) 0-G (r n) (j:ℝ)-G (r n) (-(j:ℝ)) at hn
  rw [hID n] at hn
  linarith

