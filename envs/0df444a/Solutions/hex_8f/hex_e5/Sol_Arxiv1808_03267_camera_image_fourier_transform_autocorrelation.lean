-- Prove2me | solution 1 for Arxiv1808_03267.camera_image_fourier_transform_autocorrelation
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-02T14:48:15.005193+00:00
-- url     : https://prove2.me/submissions/c94d77f7-78e7-4ba6-97a9-7df1386b8b6e

import Mathlib
import Definitions.hex_f5.hex_ec.Def_Arxiv1808_03267_Basic
import Theorems.hex_3f.hex_bd.Thm_Arxiv1808_03267_far_field_camera_intensity
import Theorems.hex_fb.hex_21.Thm_Arxiv1808_03267_wiener_khinchin_power_spectrum

open MeasureTheory Filter Topology Arxiv1808_03267
open scoped FourierTransform RealInnerProductSpace

private noncomputable def chirp (lam L : ℝ) (x : Plane) : ℂ :=
  Complex.exp (((Real.pi * ‖x‖ ^ 2 / (lam * L) : ℝ) : ℂ) * Complex.I)

private lemma norm_chirp (lam L : ℝ) (x : Plane) : ‖chirp lam L x‖ = 1 := by
  unfold chirp
  exact Complex.norm_exp_ofReal_mul_I _

private lemma continuous_chirp (lam L : ℝ) : Continuous (chirp lam L) := by
  unfold chirp
  fun_prop

private lemma tendsto_chirp (lam : ℝ) (hlam : 0 < lam) (x : Plane) :
    Tendsto (fun L : ℝ => chirp lam L x) atTop (𝓝 1) := by
  have h0 : Tendsto (fun L : ℝ => Real.pi * ‖x‖ ^ 2 / (lam * L)) atTop (𝓝 0) := by
    have hmul : Tendsto (fun L : ℝ => lam * L) atTop atTop :=
      Tendsto.const_mul_atTop hlam tendsto_id
    exact tendsto_const_nhds.div_atTop hmul
  have hc : Tendsto (fun L : ℝ => ((Real.pi * ‖x‖ ^ 2 / (lam * L) : ℝ) : ℂ) * Complex.I)
      atTop (𝓝 0) := by
    simpa using (Complex.continuous_ofReal.tendsto 0 |>.comp h0).mul_const Complex.I
  simpa [chirp, Function.comp_def, Complex.exp_zero] using
    Complex.continuous_exp.tendsto 0 |>.comp hc

private lemma norm_fresnelField_sq (lam L : ℝ) (hlamL : 0 < lam * L) (E : Plane → ℂ)
    (x' : Plane) :
    ‖fresnelField lam L E x'‖ ^ 2 =
      (lam * L)⁻¹ ^ 2 * powerSpectrum (fun x => chirp lam L x * E x) ((lam * L)⁻¹ • x') := by
  have hlamL_ne : lam * L ≠ 0 := ne_of_gt hlamL
  have hfresnel :
      fresnelField lam L E x' =
        Complex.exp (((2 * Real.pi * L / lam : ℝ) : ℂ) * Complex.I) /
            (Complex.I * ((lam * L : ℝ) : ℂ)) *
          Complex.exp (((Real.pi * ‖x'‖ ^ 2 / (lam * L) : ℝ) : ℂ) * Complex.I) *
          𝓕 (fun x => chirp lam L x * E x) ((lam * L)⁻¹ • x') := by
    unfold fresnelField
    rw [mul_assoc (Complex.exp (((2 * Real.pi * L / lam : ℝ) : ℂ) * Complex.I) /
        (Complex.I * ((lam * L : ℝ) : ℂ)))]
    congr 1
    rw [Real.fourier_eq', ← integral_const_mul]
    congr 1
    ext x
    have hnorm : ‖x' - x‖ ^ 2 = ‖x'‖ ^ 2 - 2 * inner ℝ x' x + ‖x‖ ^ 2 := norm_sub_sq_real x' x
    have hinner : inner ℝ x ((lam * L)⁻¹ • x') = (lam * L)⁻¹ * inner ℝ x' x := by
      rw [inner_smul_right, real_inner_comm]
    have hexp_real :
        Real.pi * ‖x' - x‖ ^ 2 / (lam * L) =
          Real.pi * ‖x'‖ ^ 2 / (lam * L) +
            (-2 * Real.pi * inner ℝ x ((lam * L)⁻¹ • x')) +
            Real.pi * ‖x‖ ^ 2 / (lam * L) := by
      rw [hnorm, hinner]
      field_simp [hlamL_ne]
      ring
    have hexp :
        Complex.exp (((Real.pi * ‖x' - x‖ ^ 2 / (lam * L) : ℝ) : ℂ) * Complex.I) =
          Complex.exp (((Real.pi * ‖x'‖ ^ 2 / (lam * L) : ℝ) : ℂ) * Complex.I) *
            Complex.exp (((-2 * Real.pi * inner ℝ x ((lam * L)⁻¹ • x') : ℝ) : ℂ) * Complex.I) *
            chirp lam L x := by
      unfold chirp
      rw [hexp_real]
      push_cast
      rw [add_mul, add_mul, Complex.exp_add, Complex.exp_add]
    rw [hexp]
    simp only [smul_eq_mul]
    ring
  rw [hfresnel]
  unfold powerSpectrum
  simp only [norm_mul, norm_div, Complex.norm_exp_ofReal_mul_I, Complex.norm_I, Complex.norm_real,
    Real.norm_of_nonneg (le_of_lt hlamL), one_mul, mul_one, one_div, mul_pow]

theorem solution (lam : ℝ) (hlam : 0 < lam)
    (Eillum T : Plane → ℂ) (hE1 : Integrable (objectField Eillum T))
    (hE2 : MemLp (objectField Eillum T) 2) (φ : Plane → ℝ) (x : Plane) :
    Tendsto (fun L : ℝ => 𝓕⁻ (fun x' : Plane =>
        (cameraIntensity lam L φ (objectField Eillum T) x' : ℂ)) ((lam * L)⁻¹ • x))
      atTop (𝓝 (autocorrelation (objectField Eillum T) x)) := by
  set E := objectField Eillum T
  have hcam : ∀ (L : ℝ) (x' : Plane),
      cameraIntensity lam L φ E x' = ‖fresnelField lam L E x'‖ ^ 2 :=
    (far_field_camera_intensity lam hlam Eillum T hE1 φ 0).2.1
  have hautocorr_lim :
      Tendsto (fun L : ℝ => autocorrelation (fun y => chirp lam L y * E y) x)
        atTop (𝓝 (autocorrelation E x)) := by
    unfold autocorrelation
    have hE2_shift : MemLp (fun y : Plane => ‖E (x + y)‖) 2 :=
      hE2.norm.comp_measurePreserving (measurePreserving_add_left volume x)
    have hbound_int : Integrable (fun y : Plane => ‖E y‖ * ‖E (x + y)‖) :=
      hE2.norm.integrable_mul hE2_shift
    refine tendsto_integral_filter_of_dominated_convergence
      (fun y => ‖E y‖ * ‖E (x + y)‖) ?_ ?_ hbound_int ?_
    · refine Eventually.of_forall fun L => ?_
      have h1 : AEStronglyMeasurable (fun y => (starRingEnd ℂ) (chirp lam L y * E y)) volume :=
        Complex.continuous_conj.comp_aestronglyMeasurable
          ((continuous_chirp lam L).aestronglyMeasurable.mul hE1.aestronglyMeasurable)
      have h2 : AEStronglyMeasurable (fun y => chirp lam L (x + y) * E (x + y)) volume :=
        ((continuous_chirp lam L).comp (continuous_const_add x)).aestronglyMeasurable.mul
          (hE1.aestronglyMeasurable.comp_measurePreserving (measurePreserving_add_left volume x))
      exact h1.mul h2
    · refine Eventually.of_forall fun L => Eventually.of_forall fun y => ?_
      simp only [norm_mul, Complex.norm_conj, norm_chirp, one_mul, le_refl]
    · refine Eventually.of_forall fun y => ?_
      have h1 : Tendsto (fun L : ℝ => (starRingEnd ℂ) (chirp lam L y * E y))
          atTop (𝓝 ((starRingEnd ℂ) (E y))) := by
        have ht := (tendsto_chirp lam hlam y).mul_const (E y)
        simpa [Function.comp_def] using
          (Complex.continuous_conj.tendsto (1 * E y)).comp ht
      have h2 : Tendsto (fun L : ℝ => chirp lam L (x + y) * E (x + y))
          atTop (𝓝 (E (x + y))) := by
        simpa using (tendsto_chirp lam hlam (x + y)).mul_const (E (x + y))
      exact h1.mul h2
  refine hautocorr_lim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  have hlamL : 0 < lam * L := mul_pos hlam hL
  have hlamL_ne : lam * L ≠ 0 := ne_of_gt hlamL
  set EL : Plane → ℂ := fun y => chirp lam L y * E y
  have hEL_meas : AEStronglyMeasurable EL volume :=
    (continuous_chirp lam L).aestronglyMeasurable.mul hE1.aestronglyMeasurable
  have hEL1 : Integrable EL := by
    refine hE1.norm.mono' hEL_meas (Eventually.of_forall fun y => ?_)
    simp [EL, norm_chirp]
  have hEL2 : MemLp EL 2 := by
    refine hE2.norm.mono' hEL_meas (Eventually.of_forall fun y => ?_)
    simp [EL, norm_chirp]
  rw [← wiener_khinchin_power_spectrum EL hEL1 hEL2 x]
  rw [Real.fourierInv_eq', Real.fourierInv_eq']
  have hfun :
      (fun x' : Plane =>
        Complex.exp (((2 * Real.pi * inner ℝ x' ((lam * L)⁻¹ • x) : ℝ) : ℂ) * Complex.I) •
          (cameraIntensity lam L φ E x' : ℂ)) =
      (fun x' : Plane =>
        (((lam * L)⁻¹ ^ 2 : ℝ) : ℂ) *
          (Complex.exp (((2 * Real.pi * inner ℝ ((lam * L)⁻¹ • x') x : ℝ) : ℂ) * Complex.I) •
            (powerSpectrum EL ((lam * L)⁻¹ • x') : ℂ))) := by
    ext x'
    rw [hcam, norm_fresnelField_sq lam L hlamL E x', inner_smul_right, inner_smul_left]
    simp only [smul_eq_mul, conj_trivial, Complex.ofReal_mul]
    ring
  rw [hfun, integral_const_mul]
  let g : Plane → ℂ := fun u =>
    Complex.exp (((2 * Real.pi * inner ℝ u x : ℝ) : ℂ) * Complex.I) • (powerSpectrum EL u : ℂ)
  change ∫ u : Plane, g u = (((lam * L)⁻¹ ^ 2 : ℝ) : ℂ) * ∫ x' : Plane, g ((lam * L)⁻¹ • x')
  rw [Measure.integral_comp_inv_smul volume g (lam * L)]
  have hfin : Module.finrank ℝ Plane = 2 := by
    simp [Plane]
  rw [hfin, abs_of_pos (pow_pos hlamL 2), Complex.real_smul]
  rw [← mul_assoc, ← Complex.ofReal_mul, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hlamL_ne),
    Complex.ofReal_one, one_mul]
