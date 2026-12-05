-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.boundedConvolutionFixedPointVariationV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:38:25.749837+00:00
-- url     : https://prove2.me/submissions/e37b069e-a420-4036-be6f-260dbc73350c

import Theorems.hex_a9.hex_f1.Thm_Kyprianou_Ch08_StageB_measurableBoundedFixedPointVariationV1
import Theorems.hex_dd.hex_07.Thm_Kyprianou_Ch08_StageB_boundedVariationOfConvolutionL1BoundV1
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open MeasureTheory Set Kyprianou.Ch08.StageB
open scoped ENNReal
set_option autoImplicit false

theorem solution (K B Z : ℝ → ℝ) (hKmeas : Measurable K) (hBm : Measurable B)
    (hZm : Measurable Z) (hKint : Integrable K volume) (hKp : ∀ x, 0 ≤ K x)
    (hr : (∫ y, K y) < 1)
    (L M : ℝ) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hBbd : ∀ x, |B x| ≤ L) (hZbd : ∀ x, |Z x| ≤ M)
    (hBV : BoundedVariationOn B univ)
    (hEq : ∀ x, Z x = B x + ∫ y, Z (x-y) * K y) :
    BoundedVariationOn Z univ := by
  let T := fun (g : ℝ → ℝ) (x : ℝ) => ∫ y, g (x-y) * K y
  let r : ℝ := ∫ y, K y
  let V := ENNReal.toReal (eVariationOn B univ)
  have hr0 : 0 ≤ r := integral_nonneg hKp
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  have hEq' : Z = B+T Z := funext hEq
  have hBv : eVariationOn B univ ≤ ENNReal.ofReal V := by
    rw [ENNReal.ofReal_toReal hBV]
  have hTMeas (g : ℝ → ℝ) (hg : Measurable g) : Measurable (T g) := by
    have hgm : Measurable (fun p : ℝ × ℝ => g (p.1-p.2)*K p.2) :=
      (hg.comp (measurable_fst.sub measurable_snd)).mul (hKmeas.comp measurable_snd)
    exact (hgm.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ))).measurable
  have hNorm (g : ℝ → ℝ) (A : ℝ) (hg : Measurable g) (_hA : 0 ≤ A) (hgA : ∀ x, |g x| ≤ A) (x : ℝ) :
      |T g x| ≤ r*A := by
    rw [show T g x = ∫ y, g (x-y)*K y from rfl, ← Real.norm_eq_abs, mul_comm r A, ← integral_const_mul]
    apply norm_integral_le_of_norm_le (hKint.const_mul A)
    exact ae_of_all _ (fun y => by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (hKp y)]
      exact mul_le_mul_of_nonneg_right (hgA _) (hKp y))
  have hInt (g : ℝ → ℝ) (A : ℝ) (hg : Measurable g) (hbound : ∀ x, |g x| ≤ A) (x : ℝ) :
      Integrable (fun y => g (x-y)*K y) volume := by
    refine (hKint.const_mul A).mono' ((hg.comp (by fun_prop)).aestronglyMeasurable.mul hKint.aestronglyMeasurable) ?_
    apply ae_of_all _
    intro y
    change ‖g (x-y)*K y‖ ≤ A*K y
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (hKp y)]
    exact mul_le_mul_of_nonneg_right (hbound _) (hKp y)
  have hLip (g h : ℝ → ℝ) (A C D : ℝ) (hg : Measurable g) (hh : Measurable h)
      (hD : 0 ≤ D) (hga : ∀ x, |g x| ≤ A) (hhc : ∀ x, |h x| ≤ C)
      (hde : ∀ x, |g x-h x| ≤ D) (x : ℝ) : |T g x - T h x| ≤ r*D := by
    have he : T g x - T h x = T (g-h) x := by
      dsimp [T]
      rw [← integral_sub (hInt g A hg hga x) (hInt h C hh hhc x)]
      simp only [sub_mul]
    rw [he]
    exact hNorm (g-h) D (hg.sub hh) hD hde x
  have hVar (g : ℝ → ℝ) (A V' : ℝ) (hg : Measurable g) (_hA : 0 ≤ A) (hV' : 0 ≤ V')
      (hgbd : ∀ x, |g x| ≤ A) (hgv : eVariationOn g univ ≤ ENNReal.ofReal V') :
      eVariationOn (T g) univ ≤ ENNReal.ofReal (r*V') := by
    have hBVg : BoundedVariationOn g univ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hgv
    have hVle := (ENNReal.le_ofReal_iff_toReal_le hBVg hV').1 hgv
    have h := boundedVariationOfConvolutionL1BoundV1 g K hg hKint A hgbd hBVg
    calc
      _ ≤ ENNReal.ofReal ((eVariationOn g univ).toReal * ∫ y, |K y|) := h
      _ ≤ _ := by
        simp only [abs_of_nonneg (hKp _)]
        exact ENNReal.ofReal_le_ofReal (by simpa only [mul_comm] using mul_le_mul_of_nonneg_right hVle hr0)
  have hv := measurableBoundedFixedPointVariationV1 T r hr0 hr hTMeas hNorm hLip hVar
    B Z hBm hZm L M V hL hM hV hBbd hZbd hBv hEq'
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hv
