-- Prove2me | solution 1 for nonnegativeCharacteristicRealPartIntegrableIffLocalMassBoundV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T19:01:48.26057+00:00
-- url     : https://prove2.me/submissions/c1b616c7-9138-4e10-90c4-7c332056884d

import Mathlib
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Theorems.hex_ca.hex_8c.Thm_Kyprianou_Ch07_cosineIntegralOfTentWindowV1
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology FourierTransform
set_option autoImplicit false

theorem solution
    (M : Measure ℝ) [IsProbabilityMeasure M]
    (hPos : ∀ θ : ℝ, 0 ≤ (charFun M θ).re) :
    Integrable (fun θ : ℝ => (charFun M θ).re) volume ↔
      ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ n : ℕ,
        ENNReal.ofReal ((2:ℝ)^n) * M {x | |x| ≤ (((2:ℝ)^n)⁻¹)} ≤ C := by
  have uniformTriangleTestsIffLocalMassBoundV1
      (μ : Measure ℝ) [IsFiniteMeasure μ] :
      let a (n : ℕ) : ℝ := 2^n
      let B (n : ℕ) : Set ℝ := {x | |x| ≤ (a n)⁻¹}
      let triangle (n : ℕ) (x : ℝ) : ℝ≥0∞ :=
        ENNReal.ofReal (a n * max 0 (1-a n*|x|))
      (∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ n, ENNReal.ofReal (a n) * μ (B n) ≤ C) ↔
      (∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ n, (∫⁻ x, triangle n x ∂μ) ≤ C) := by
    classical
    dsimp only
    let a (n : ℕ) : ℝ := 2^n
    let B (n : ℕ) : Set ℝ := {x | |x| ≤ (a n)⁻¹}
    let f (n : ℕ) (x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (a n * max 0 (1-a n*|x|))
    change (∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ n, ENNReal.ofReal (a n) * μ (B n) ≤ C) ↔
      (∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ n, (∫⁻ x, f n x ∂μ) ≤ C)
    have ha (n : ℕ) : 0 < a n := by dsimp [a]; positivity
    have hB (n : ℕ) : MeasurableSet (B n) := measurableSet_le continuous_abs.measurable measurable_const
    have h_succ (n : ℕ) : a (n+1) = 2*a n := by dsimp [a]; rw [pow_succ]; ring
    have hconst (n : ℕ) (c : ℝ≥0∞) :
        (∫⁻ x, (B n).indicator (fun _ => c) x ∂μ) = c * μ (B n) := by
      rw [lintegral_indicator (hB n), lintegral_const, Measure.restrict_apply_univ]
    have hUpper (n : ℕ) : (∫⁻ x, f n x ∂μ) ≤ ENNReal.ofReal (a n) * μ (B n) := by
      rw [← hconst]
      apply lintegral_mono
      intro x
      by_cases hx : x ∈ B n
      · rw [indicator_of_mem hx]
        apply ENNReal.ofReal_le_ofReal
        calc
          _ ≤ a n * 1 := by
            apply mul_le_mul_of_nonneg_left _ (ha n).le
            apply max_le (by norm_num)
            exact sub_le_self _ (mul_nonneg (ha n).le (abs_nonneg _))
          _ = _ := mul_one _
      · rw [indicator_of_notMem hx]
        have hu : 1 ≤ a n * |x| := by
          have hbad : (a n)⁻¹ < |x| := lt_of_not_ge hx
          rw [← one_div] at hbad
          exact ((div_lt_iff₀ (ha n)).mp hbad).le.trans_eq (mul_comm _ _)
        simp [f,max_eq_left (sub_nonpos.mpr hu)]
    have hLower (n : ℕ) :
        ENNReal.ofReal (a n / 2) * μ (B (n+1)) ≤ ∫⁻ x, f n x ∂μ := by
      rw [← hconst]
      apply lintegral_mono
      intro x
      by_cases hx : x ∈ B (n+1)
      · rw [indicator_of_mem hx]
        apply ENNReal.ofReal_le_ofReal
        have hbound : |x| * a (n+1) ≤ 1 := by
          apply (le_div_iff₀ (ha (n+1))).mp
          simpa only [one_div] using (show |x| ≤ (a (n+1))⁻¹ from hx)
        rw [h_succ] at hbound
        have hv : (1:ℝ)/2 ≤ 1-a n*|x| := by nlinarith
        calc
          a n / 2 = a n * (1/2) := by ring
          _ ≤ a n * max 0 (1-a n*|x|) :=
            mul_le_mul_of_nonneg_left (hv.trans (le_max_right _ _)) (ha n).le
      · simp [indicator_of_notMem hx]
    constructor
    · rintro ⟨C,hC,h⟩
      exact ⟨C,hC,fun n => (hUpper n).trans (h n)⟩
    · rintro ⟨C,hC,h⟩
      refine ⟨max (μ univ) (4*C), ?_, ?_⟩
      · by_cases hh : μ univ ≤ 4*C
        · rw [max_eq_right hh]
          exact ENNReal.mul_ne_top (by norm_num) hC
        · rw [max_eq_left (le_of_not_ge hh)]
          exact measure_ne_top _ _
      · rintro (_|n)
        · simp only [a,pow_zero,ENNReal.ofReal_one,one_mul]
          exact (measure_mono (subset_univ _)).trans (le_max_left _ _)
        · have he : ENNReal.ofReal (a (n+1)) = 4 * ENNReal.ofReal (a n/2) := by
            rw [h_succ,show (4:ℝ≥0∞) = ENNReal.ofReal 4 from by norm_num,
              ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4)]
            congr 1
            ring
          rw [he,mul_assoc]
          have hb : ENNReal.ofReal (a n / 2) * μ (B (n+1)) ≤ C := (hLower n).trans (h n)
          have hc : 4 * (ENNReal.ofReal (a n / 2) * μ (B (n+1))) ≤ 4*C := by gcongr
          exact hc.trans (le_max_right _ _)


  have integrableIffBoundedNonnegativeApproximationTestsV1
      {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (F : Ω → ℝ)
      (hm : Measurable F) (hf : ∀ x, 0 ≤ F x)
      (k : ℕ → Ω → ℝ≥0∞) (hk : ∀ n, Measurable (k n))
      (hb : ∀ n x, k n x ≤ 1)
      (hl : ∀ x, Tendsto (fun n => k n x) atTop (𝓝 1)) :
      Integrable F μ ↔ ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ n,
        (∫⁻ x, k n x * ENNReal.ofReal (F x) ∂μ) ≤ C := by
    have hmeas (n : ℕ) : Measurable (fun x => k n x * ENNReal.ofReal (F x)) :=
      (hk n).mul hm.ennreal_ofReal
    have hfi := hasFiniteIntegral_iff_ofReal (Eventually.of_forall hf) (μ := μ)
    constructor
    · intro hI
      refine ⟨_,hfi.mp hI.2,fun n => lintegral_mono (fun x => ?_)⟩
      calc
        _ ≤ 1 * ENNReal.ofReal (F x) := by gcongr; exact hb n x
        _ = _ := one_mul _
    · rintro ⟨C,hC,hBound⟩
      refine ⟨hm.aestronglyMeasurable,hfi.mpr (lt_of_le_of_lt ?_ hC)⟩
      have ht (x : Ω) : Tendsto (fun n => k n x * ENNReal.ofReal (F x)) atTop
          (𝓝 (ENNReal.ofReal (F x))) := by
        simpa only [one_mul] using ENNReal.Tendsto.mul (hl x)
          (.inl one_ne_zero) tendsto_const_nhds (.inr ENNReal.one_ne_top)
      calc
        _ = ∫⁻ x, liminf (fun n => k n x * ENNReal.ofReal (F x)) atTop ∂μ :=
          lintegral_congr fun x => (ht x).liminf_eq.symm
        _ ≤ liminf (fun n => ∫⁻ x, k n x * ENNReal.ofReal (F x) ∂μ) atTop :=
          lintegral_liminf_le hmeas
        _ ≤ liminf (fun _ : ℕ => C) atTop := liminf_le_liminf (Eventually.of_forall hBound)
        _ = _ := by simp


  have integralCosineRepresentationAgainstProbabilityV1
      (M : Measure ℝ) [IsProbabilityMeasure M]
      (G K : ℝ → ℝ) (hK : Integrable K volume) (hk : Measurable K)
      (c : ℝ)
      (hG : ∀ x, G x = ∫ u : ℝ, K u * Real.cos (c*u*x) ∂volume) :
      (∫ x, G x ∂M) = ∫ u : ℝ, K u * (charFun M (c*u)).re ∂volume := by
    have hC (u x : ℝ) : (Complex.exp ((↑(c*u):ℂ) * (x:ℂ) * Complex.I)).re =
        Real.cos (c*u*x) := by
      simp [Complex.exp_re,Complex.mul_re,Complex.mul_im]
    have hChar (u : ℝ) : (charFun M (c*u)).re = ∫ x, Real.cos (c*u*x) ∂M := by
      rw [charFun_apply_real]
      have hi : Integrable (fun x : ℝ => Complex.exp ((↑(c*u):ℂ) * (x:ℂ) * Complex.I)) M := by
        apply (integrable_const (1:ℝ)).mono' (by fun_prop)
        filter_upwards [] with x
        simp [Complex.norm_exp,Complex.mul_re,Complex.mul_im]
      have he := integral_re hi
      change (∫ x, (Complex.exp ((↑(c*u):ℂ) * (x:ℂ) * Complex.I)).re ∂M) =
        (∫ x, Complex.exp ((↑(c*u):ℂ) * (x:ℂ) * Complex.I) ∂M).re at he
      rw [← he]
      exact integral_congr_ae (Eventually.of_forall (hC u))
    rw [show G = (fun x => ∫ u : ℝ, K u * Real.cos (c*u*x) ∂volume) from funext hG]
    have hb : Integrable (fun s : ℝ × ℝ => ‖K s.2‖) (M.prod volume) :=
      hK.norm.comp_snd M
    have hm : Measurable (fun s : ℝ × ℝ => K s.2 * Real.cos (c*s.2*s.1)) := by
      fun_prop
    have hi : Integrable (fun s : ℝ × ℝ => K s.2 * Real.cos (c*s.2*s.1)) (M.prod volume) := by
      apply hb.mono' hm.aestronglyMeasurable
      apply Eventually.of_forall
      intro s
      rw [norm_mul,Real.norm_eq_abs (Real.cos _)]
      exact mul_le_of_le_one_right (norm_nonneg _) (abs_le.mpr ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩)
    rw [integral_integral_swap hi]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro u
    change (∫ x, K u * Real.cos (c*u*x) ∂M) = K u * (charFun M (c*u)).re
    rw [integral_const_mul,hChar]


  have continuousRealFourierInverseIsCosineIntegralV1
      (F K : ℝ → ℝ) (hFc : Continuous F) (hFi : Integrable F volume)
      (hKi : Integrable K volume) (hKm : Measurable K)
      (hFK : 𝓕 (fun x : ℝ => (F x : ℂ)) = fun u : ℝ => (K u : ℂ)) :
      ∀ x : ℝ, F x = ∫ u : ℝ, K u * Real.cos ((2*Real.pi)*u*x) := by
    have hFc' : Continuous (fun x : ℝ => (F x : ℂ)) := Complex.continuous_ofReal.comp hFc
    have hFi' : Integrable (fun x : ℝ => (F x : ℂ)) volume := by
      apply hFi.norm.mono' ((Complex.continuous_ofReal.comp hFc).aestronglyMeasurable)
      exact Eventually.of_forall (fun x => by simp)
    have hKi' : Integrable (fun u : ℝ => (K u : ℂ)) volume := by
      apply hKi.norm.mono' ((Complex.continuous_ofReal.measurable.comp hKm).aestronglyMeasurable)
      exact Eventually.of_forall (fun u => by simp)
    have hF := hFc'.fourierInv_fourier_eq hFi' (hFK.symm ▸ hKi')
    intro x
    have hx := congrFun hF x
    rw [hFK,Real.fourierInv_eq'] at hx
    have hInner (u : ℝ) : inner ℝ u x = u*x := by simp [Real.inner_apply,mul_comm]
    simp_rw [hInner] at hx
    let A (u : ℝ) : ℂ := Complex.exp (↑(2 * Real.pi * (u*x)) * Complex.I) • (K u : ℂ)
    have hAi : Integrable A volume := by
      apply hKi.norm.mono' (show AEStronglyMeasurable A volume from
        (show Measurable A from by dsimp [A]; fun_prop).aestronglyMeasurable)
      apply Eventually.of_forall
      intro u
      simp [A,norm_smul,Complex.norm_exp,Complex.mul_re]
    change (∫ u, A u) = (F x:ℂ) at hx
    have hRe := integral_re hAi
    change (∫ u, (A u).re) = (∫ u, A u).re at hRe
    rw [hx,Complex.ofReal_re] at hRe
    rw [← hRe]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro u
    simp [A,smul_eq_mul,Complex.mul_re,Complex.mul_im,Complex.exp_re,mul_assoc,mul_left_comm,mul_comm]


  have normalizedTentFourierSincSquaredV1 (r : ℝ) (hr : 0 < r) :
      let G (x : ℝ) := max 0 (r-|x|)/r^2
      let K (u : ℝ) := Real.sinc (Real.pi*r*u)^2
      Continuous G ∧ Integrable G volume ∧
        (𝓕 (fun x => (G x:ℂ))) = (fun u => (K u:ℂ)) := by
    classical
    let F (x : ℝ) := max 0 (r-|x|)
    let G (x : ℝ) := F x/r^2
    let Gc (x : ℝ) : ℂ := G x
    let K (u : ℝ) := Real.sinc (Real.pi*r*u)^2
    have hF : Continuous F := by dsimp only [F]; fun_prop
    have hs : Function.support F ⊆ Icc (-r) r := by
      intro x hx
      by_contra! hbad
      have habs : r < |x| := lt_of_not_ge (fun h => hbad (abs_le.mp h))
      exact hx (max_eq_left (sub_nonpos.mpr habs.le))
    have hcpt : HasCompactSupport F := by
      apply HasCompactSupport.intro isCompact_Icc
      intro x hx
      exact Function.notMem_support.mp (notMem_subset hs hx)
    have hFi : Integrable F volume := hF.integrable_of_hasCompactSupport hcpt
    have hG : Continuous G := hF.div_const _
    have hGi : Integrable G volume := hFi.div_const _
    have hGc : Integrable Gc volume := by
      apply hGi.norm.mono' ((Complex.continuous_ofReal.comp hG).aestronglyMeasurable)
      exact Eventually.of_forall (fun x => by simp [Gc])
    change Continuous G ∧ Integrable G volume ∧ 𝓕 Gc = _
    refine ⟨hG,hGi,?_⟩
    funext u
    let c := 2*Real.pi*u
    let J (x : ℝ) : ℂ := Complex.exp (↑(-c*x) * Complex.I) * Gc x
    have hJ : Integrable J volume := by
      apply hGc.norm.mono' (by
        have : Continuous J := by dsimp only [J,Gc]; fun_prop
        exact this.aestronglyMeasurable)
      exact Eventually.of_forall (fun x => by simp [J,norm_mul,Complex.norm_exp,Complex.mul_re])
    have hInt : 𝓕 Gc u = ∫ x, J x := by
      rw [Real.fourier_eq']
      apply integral_congr_ae
      apply Eventually.of_forall
      intro x
      change Complex.exp (↑(-2 * Real.pi * inner ℝ x u) * Complex.I) • Gc x = J x
      rw [smul_eq_mul,show inner ℝ x u = x*u from by simp [Real.inner_apply,mul_comm]]
      unfold J c
      congr 2
      push_cast
      ring
    have hExp (x : ℝ) :
        (Complex.exp (↑(-c*x) * Complex.I)).re = Real.cos (c*x) ∧
        (Complex.exp (↑(-c*x) * Complex.I)).im = -Real.sin (c*x) := by
      constructor <;> simp [Complex.mul_re,Complex.mul_im,Complex.exp_re,Complex.exp_im,neg_mul]
    have hjr (x : ℝ) : (J x).re = (F x/r^2) * Real.cos (c*x) := by
      change (Complex.exp (↑(-c*x) * Complex.I) * (↑(G x):ℂ)).re = G x * Real.cos (c*x)
      rw [Complex.mul_re,(hExp x).1,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,mul_comm]
    have hji (x : ℝ) : (J x).im = -(F x/r^2) * Real.sin (c*x) := by
      change (Complex.exp (↑(-c*x) * Complex.I) * (↑(G x):ℂ)).im = -(G x) * Real.sin (c*x)
      rw [Complex.mul_im,(hExp x).2,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_add]
      ring
    apply Complex.ext
    · rw [hInt,Complex.ofReal_re]
      have hh := integral_re hJ
      change (∫ x, (J x).re) = (∫ x, J x).re at hh
      rw [← hh]
      simp_rw [hjr]
      have hR :
          (∫ x : ℝ, (F x/r^2) * Real.cos (c*x)) =
          (r^2)⁻¹ * ∫ x in Icc (-r) r, (r-|x|)*Real.cos (c*x) := by
        calc
          _ = ∫ x : ℝ, (r^2)⁻¹ * (F x * Real.cos (c*x)) := by
            apply integral_congr_ae
            apply Eventually.of_forall
            intro x
            change (F x/r^2)*Real.cos (c*x) = (r^2)⁻¹ * (F x*Real.cos (c*x))
            rw [div_eq_mul_inv]
            ring
          _ = (r^2)⁻¹ * ∫ x : ℝ, F x * Real.cos (c*x) := integral_const_mul _ _
          _ = _ := by
            congr 1
            rw [← integral_indicator measurableSet_Icc]
            apply integral_congr_ae
            apply Eventually.of_forall
            intro x
            by_cases hx : x ∈ Icc (-r) r
            · rw [indicator_of_mem hx]
              simp only [F,max_eq_right (sub_nonneg.mpr (abs_le.mpr hx))]
            · rw [indicator_of_notMem hx]
              have hFx : F x = 0 := Function.notMem_support.mp (notMem_subset hs hx)
              simp [hFx]
      rw [hR,show (∫ x : ℝ in Icc (-r) r, (r - |x|) * Real.cos (c*x)) =
        ∫ x : ℝ in Icc (-r) r, (r - |x|) * Real.cos (x*c) from by
          simp only [mul_comm c],Kyprianou.Ch07.cosineIntegralOfTentWindowV1 r c hr.le]
      by_cases hu : u = 0
      · subst u
        simp [c,K,hr.ne']
      · have hp := Real.pi_pos.ne'
        have hcx : c ≠ 0 := by dsimp [c]; exact mul_ne_zero (mul_ne_zero (by norm_num) hp) hu
        have harg : Real.pi*r*u ≠ 0 := mul_ne_zero (mul_ne_zero hp hr.ne') hu
        rw [if_neg hcx,Real.sinc_of_ne_zero harg]
        have ha : r*c = 2*(Real.pi*r*u) := by dsimp [c]; ring
        rw [ha,Real.cos_two_mul]
        have ht : Real.sin (Real.pi*r*u)^2 + Real.cos (Real.pi*r*u)^2 = 1 := Real.sin_sq_add_cos_sq _
        have hNum : 2*(1-(2*Real.cos (Real.pi*r*u)^2-1)) = 4*Real.sin (Real.pi*r*u)^2 := by nlinarith
        rw [hNum]
        dsimp [c]
        field_simp [hp,hr.ne',hu] <;> ring
    · rw [hInt,Complex.ofReal_im]
      have hh := integral_im hJ
      change (∫ x, (J x).im) = (∫ x, J x).im at hh
      rw [← hh]
      let I (x : ℝ) := (J x).im
      have hodd (x : ℝ) : I (-x) = -I x := by dsimp only [I]; rw [hji,hji,mul_neg,Real.sin_neg]; simp [F]
      have he : (∫ x, I (-x)) = ∫ x, I x := integral_neg_eq_self I volume
      simp_rw [hodd,integral_neg] at he
      change (∫ x : ℝ, I x) = 0
      linarith
  classical
  let a (n : ℕ) : ℝ := 2^n
  let r (n : ℕ) : ℝ := (a n)⁻¹
  let c : ℝ := 2*Real.pi
  let F (u : ℝ) := (charFun M (c*u)).re
  let G (n : ℕ) (x : ℝ) := max 0 (r n - |x|)/(r n)^2
  let K (n : ℕ) (u : ℝ) := (Real.sinc (Real.pi*r n*u))^2
  let L (n : ℕ) (u : ℝ) := ENNReal.ofReal (K n u)
  have ha (n : ℕ) : 0 < a n := by dsimp [a]; positivity
  have hr (n : ℕ) : 0 < r n := inv_pos.mpr (ha n)
  have hc : 0<c := by dsimp [c]; positivity
  have hcF : Continuous F := Complex.continuous_re.comp (continuous_charFun.comp (continuous_const.mul continuous_id))
  have hF0 (x : ℝ) : 0 ≤ F x := hPos _
  have hF1 (x : ℝ) : F x ≤ 1 := (Complex.re_le_norm _).trans (norm_charFun_le_one _)
  have hKcont (n : ℕ) : Continuous (K n) := (Real.continuous_sinc.comp (continuous_const.mul continuous_id)).pow 2
  have hKpos (n : ℕ) (x : ℝ) : 0 ≤ K n x := sq_nonneg _
  have hK1 (n : ℕ) (x : ℝ) : K n x ≤ 1 := by
    dsimp only [K]
    nlinarith [Real.neg_one_le_sinc (Real.pi*r n*x),Real.sinc_le_one (Real.pi*r n*x),
      mul_nonneg (sub_nonneg.mpr (Real.sinc_le_one (Real.pi*r n*x)))
        (by linarith [Real.neg_one_le_sinc (Real.pi*r n*x)] : 0 ≤ 1 + Real.sinc (Real.pi*r n*x))]
  have hKbase : Integrable (fun x => (Real.sinc x)^2) volume := by
    apply (integrable_inv_one_add_sq.const_mul 2).mono'
      (Real.continuous_sinc.pow 2).aestronglyMeasurable
    apply Eventually.of_forall
    intro x
    change ‖Real.sinc x ^ 2‖ ≤ _
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    change Real.sinc x ^ 2 ≤ 2*(1+x^2)⁻¹
    rw [← div_eq_mul_inv]
    have hden : (0:ℝ) < 1+x^2 := by positivity
    by_cases hx : x^2 ≤ 1
    · calc
        _ ≤ 1 := by
          nlinarith [mul_nonneg (sub_nonneg.mpr (Real.sinc_le_one x))
            (by linarith [Real.neg_one_le_sinc x] : 0 ≤ 1 + Real.sinc x)]
        (1:ℝ) ≤ 2/(1+x^2) := (le_div_iff₀ hden).mpr (by nlinarith)
    · have hx0 : x ≠ 0 := fun h => hx (by simp [h])
      have hs : Real.sin x^2 ≤ 1 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr (Real.sin_le_one x))
          (by linarith [Real.neg_one_le_sin x] : 0 ≤ 1+Real.sin x)]
      rw [Real.sinc_of_ne_zero hx0,div_pow]
      calc
        _ ≤ (1:ℝ)/x^2 := div_le_div_of_nonneg_right hs (sq_nonneg _)
        _ ≤ 2/(1+x^2) := (div_le_div_iff₀ (sq_pos_of_ne_zero hx0) hden).2 (by nlinarith [le_of_not_ge hx])
  have hKi (n : ℕ) : Integrable (K n) volume :=
    hKbase.comp_mul_left' (show Real.pi*r n ≠ 0 from (mul_pos Real.pi_pos (hr n)).ne')
  have hKL (x : ℝ) : Tendsto (fun n => L n x) atTop (𝓝 1) := by
    have hlim : Tendsto r atTop (𝓝 0) := by
      simpa only [r,a,← inv_pow] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ ((2:ℝ)⁻¹) by norm_num)
          (show (2:ℝ)⁻¹ < 1 by norm_num))
    have hC : Continuous (fun v : ℝ => ENNReal.ofReal ((Real.sinc (Real.pi*v*x))^2)) :=
      ENNReal.continuous_ofReal.comp ((Real.continuous_sinc.comp (by fun_prop)).pow 2)
    simpa [Function.comp_def,L,K] using (hC.continuousAt (x := 0)).tendsto.comp hlim
  have hFat := integrableIffBoundedNonnegativeApproximationTestsV1 volume F hcF.measurable hF0
    L (fun n => (hKcont n).measurable.ennreal_ofReal)
      (fun n x => ENNReal.ofReal_le_one.mpr (hK1 n x)) hKL
  have hEq (n : ℕ) :
      (∫⁻ x, ENNReal.ofReal (G n x) ∂M) =
        ∫⁻ u, L n u * ENNReal.ofReal (F u) ∂volume := by
    obtain ⟨hGc,hGi,hTransform⟩ := normalizedTentFourierSincSquaredV1 (r n) (hr n)
    have hCos := continuousRealFourierInverseIsCosineIntegralV1 (G n) (K n) hGc hGi
      (hKi n) (hKcont n).measurable hTransform
    have hBochner := integralCosineRepresentationAgainstProbabilityV1 M (G n) (K n)
      (hKi n) (hKcont n).measurable c (by simpa only [c] using hCos)
    have hGM : Integrable (G n) M := by
      apply (integrable_const ((r n)/(r n)^2)).mono' hGc.aestronglyMeasurable
      apply Eventually.of_forall
      intro x
      have h0 : 0 ≤ G n x := div_nonneg (le_max_left _ _) (sq_nonneg _)
      rw [Real.norm_of_nonneg h0]
      exact div_le_div_of_nonneg_right
        (max_le (hr n).le (sub_le_self _ (abs_nonneg _))) (sq_nonneg _)
    have hKiF : Integrable (fun u => K n u * F u) volume := by
      apply (hKi n).mono' (((hKcont n).mul hcF).aestronglyMeasurable)
      apply Eventually.of_forall
      intro u
      change ‖K n u * F u‖ ≤ K n u
      rw [norm_mul,Real.norm_of_nonneg (hF0 u),Real.norm_of_nonneg (hKpos n u)]
      exact mul_le_of_le_one_right (hKpos n u) (hF1 u)
    rw [← ofReal_integral_eq_lintegral_ofReal hGM
          (Eventually.of_forall (fun x => div_nonneg (le_max_left _ _) (sq_nonneg _))),
      show (∫ x, G n x ∂M) = (∫ u, K n u*F u ∂volume) from hBochner,
      ofReal_integral_eq_lintegral_ofReal hKiF
        (Eventually.of_forall (fun u => mul_nonneg (hKpos n u) (hF0 u)))]
    exact lintegral_congr (fun u => ENNReal.ofReal_mul (hKpos n u))
  have hTent (n : ℕ) (x : ℝ) : G n x = a n*max 0 (1-a n*|x|) := by
    have hh : r n * (a n) = 1 := inv_mul_cancel₀ (ha n).ne'
    have hmul : r n * (1-a n*|x|) = r n-|x| := by
      calc
        _ = r n - (r n * a n) * |x| := by ring
        _ = _ := by rw [hh,one_mul]
    have hmax : max 0 (r n-|x|) = r n * max 0 (1-a n*|x|) := by
      rw [← hmul]
      by_cases hm : 0 ≤ 1-a n*|x|
      · rw [max_eq_right hm,max_eq_right (mul_nonneg (hr n).le hm)]
      · have hn : 1-a n*|x| ≤ 0 := le_of_not_ge hm
        rw [max_eq_left hn,max_eq_left (mul_nonpos_of_nonneg_of_nonpos (hr n).le hn),mul_zero]
    unfold G
    rw [hmax]
    have hdiv : r n / r n^2 = a n := by
      change (a n)⁻¹ / ((a n)⁻¹)^2 = a n
      field_simp [(ha n).ne'] <;> ring
    calc
      _ = (r n / r n^2) * max 0 (1-a n*|x|) := by ring
      _ = _ := by rw [hdiv]
  have hBall := uniformTriangleTestsIffLocalMassBoundV1 M
  change Integrable (fun θ : ℝ => (charFun M θ).re) volume ↔ _
  rw [← integrable_comp_mul_left_iff _ hc.ne']
  change Integrable F volume ↔ _
  rw [hFat]
  simp_rw [← hEq,hTent]
  simpa only [a,lt_top_iff_ne_top] using hBall.symm
