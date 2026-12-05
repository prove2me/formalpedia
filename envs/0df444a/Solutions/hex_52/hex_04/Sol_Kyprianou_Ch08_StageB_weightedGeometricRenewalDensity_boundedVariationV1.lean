-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.weightedGeometricRenewalDensity_boundedVariationV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:40:05.800619+00:00
-- url     : https://prove2.me/submissions/438cd69a-6262-40b8-be3e-0937eed1a2a7

import Theorems.hex_c0.hex_14.Thm_Kyprianou_Ch08_StageB_boundedConvolutionFixedPointVariationV1
import Theorems.hex_dd.hex_07.Thm_Kyprianou_Ch08_StageB_boundedVariationOfConvolutionL1BoundV1
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Ring

open Filter Set MeasureTheory Kyprianou.Ch08.StageB
open scoped ENNReal Topology
set_option autoImplicit false

private theorem varAddBound (f g : ℝ → ℝ) :
    eVariationOn (f + g) univ ≤ eVariationOn f univ + eVariationOn g univ := by
  apply iSup_le
  rintro ⟨n, u, hu, hU⟩
  calc
    _ ≤ ∑ i ∈ Finset.range n,
        (edist (f (u (i+1))) (f (u i)) + edist (g (u (i+1))) (g (u i))) := by
      apply Finset.sum_le_sum
      intro i hi
      simp_rw [Pi.add_apply, edist_dist, Real.dist_eq,
        ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      rw [show f (u (i+1)) + g (u (i+1)) - (f (u i)+g (u i)) =
        (f (u (i+1))-f (u i)) + (g (u (i+1))-g (u i)) by ring]
      exact abs_add_le _ _
    _ ≤ _ := by
      rw [Finset.sum_add_distrib]
      exact add_le_add (eVariationOn.sum_le hu hU) (eVariationOn.sum_le hu hU)



theorem solution
    (K R : ℝ → ℝ) (hKm : Measurable K) (hRm : Measurable R)
    (hKI : Integrable K volume) (hRI : Integrable R volume)
    (hKp : ∀ x, 0 ≤ K x) (hKmass : (∫ y : ℝ, K y) < 1)
    (hKBV : BoundedVariationOn (fun x : ℝ => x*K x) univ)
    (M : ℝ) (hM : 0 ≤ M) (hRbd : ∀ x, |x*R x| ≤ M)
    (hEq : ∀ x, R x = K x + ∫ y : ℝ, K y * R (x-y)) :
    BoundedVariationOn (fun x : ℝ => x*R x) univ := by
  let A : ℝ → ℝ := fun x => x*K x
  let Z : ℝ → ℝ := fun x => x*R x
  let J : ℝ → ℝ := fun x => ∫ y : ℝ, A (x-y) * R y
  let B : ℝ → ℝ := A + J
  let L := (eVariationOn A univ).toReal
  have hL : 0 ≤ L := ENNReal.toReal_nonneg
  have hAbd (x : ℝ) : |A x| ≤ L := by
    have h := hKBV.dist_le (mem_univ x) (mem_univ (0 : ℝ))
    simpa only [A, L, zero_mul, Real.dist_eq, sub_zero] using h
  have hAm : Measurable A := measurable_id.mul hKm
  have hZm : Measurable Z := measurable_id.mul hRm
  have hJm : Measurable J := by
    have hm : Measurable (fun p : ℝ × ℝ => A (p.1-p.2) * R p.2) :=
      (hAm.comp (measurable_fst.sub measurable_snd)).mul (hRm.comp measurable_snd)
    exact (hm.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ))).measurable
  have hBm : Measurable B := hAm.add hJm
  have hJBV : BoundedVariationOn J univ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (boundedVariationOfConvolutionL1BoundV1 A R hAm hRI L hAbd hKBV)
  have hBBV : BoundedVariationOn B univ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hKBV,hJBV⟩) (varAddBound A J)
  have hJbd (x : ℝ) : |J x| ≤ L * ∫ y : ℝ, |R y| := by
    rw [← Real.norm_eq_abs, ← integral_const_mul]
    apply norm_integral_le_of_norm_le (hRI.norm.const_mul L)
    exact Eventually.of_forall fun y => by
      rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hAbd _) (norm_nonneg _)
  let L' := L + L * ∫ y : ℝ, |R y|
  have hL' : 0 ≤ L' :=
    add_nonneg hL (mul_nonneg hL (integral_nonneg fun y => abs_nonneg _))
  have hBbd (x : ℝ) : |B x| ≤ L' :=
    (abs_add_le _ _).trans (add_le_add (hAbd x) (hJbd x))
  have hAInt (x : ℝ) : Integrable (fun y : ℝ => A y * R (x-y)) volume := by
    have hR := (integrable_comp_sub_left R x).2 hRI
    refine (hR.norm.const_mul L).mono' (hAm.aestronglyMeasurable.mul hR.aestronglyMeasurable) ?_
    exact Eventually.of_forall fun y => by
      change ‖A y * R (x-y)‖ ≤ L * ‖R (x-y)‖
      rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hAbd _) (norm_nonneg _)
  have hZInt (x : ℝ) : Integrable (fun y : ℝ => Z (x-y) * K y) volume := by
    refine (hKI.norm.const_mul M).mono'
      ((hZm.comp (measurable_const.sub measurable_id)).aestronglyMeasurable.mul hKI.aestronglyMeasurable) ?_
    exact Eventually.of_forall fun y => by
      change ‖Z (x-y) * K y‖ ≤ M * ‖K y‖
      rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hRbd _) (norm_nonneg _)
  have hAeq (x : ℝ) : J x = ∫ y : ℝ, A y * R (x-y) := by
    unfold J
    rw [← integral_sub_left_eq_self (fun y => A y * R (x-y)) volume x]
    simp only [sub_sub_cancel]
  have hZEq (x : ℝ) : Z x = B x + ∫ y : ℝ, Z (x-y) * K y := by
    change x*R x = A x + J x + _
    rw [hEq x, mul_add, hAeq, add_assoc, ← integral_const_mul,
      ← integral_add (hAInt x) (hZInt x)]
    congr 1
    apply integral_congr_ae
    exact Eventually.of_forall fun y => by
      change x * (K y * R (x-y)) = y*K y*R (x-y) + ((x-y)*R (x-y))*K y
      ring
  exact boundedConvolutionFixedPointVariationV1 K B Z hKm hBm hZm hKI hKp hKmass
    L' M hL' hM hBbd hRbd hBBV hZEq
