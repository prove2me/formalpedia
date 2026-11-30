-- Prove2me | solution 1 for Kyprianou.Ch05.normalisedCutoffLevyTailIntegrableV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T23:25:57.523715+00:00
-- url     : https://prove2.me/submissions/e68f830c-1876-4844-a44a-cb479849d801

import Mathlib
import Definitions.hex_d8.hex_0e.Def_Kyprianou_Ch05_RenewalMeasure
open MeasureTheory Filter Set Kyprianou.Ch05
open scoped NNReal ENNReal
set_option autoImplicit false
theorem solution
    (Pi : Measure Real) (a b C : Real) (ha : 0 < a) (hb : 0 ≤ b) (hC : 0 < C)
    (hfin : ∀ r : Real, 0 < r → Pi (Ioi r) ≠ ⊤)
    (hi : IntegrableOn (fun t : Real => (Pi (Ioi t)).toReal) (Ici 0))
    (g : Real → Real) (hg : Antitone g)
    (heq : ∀ t : Real, 0 ≤ t → g t = (Pi (Ioi (t+a))).toReal / C) :
    Integrable (fun t : Real => if b < t then g t else 0) := by
  have hm : Measurable (fun t : Real => if b < t then g t else 0) :=
    Measurable.ite measurableSet_Ioi hg.measurable measurable_const
  have hI := (integrable_indicator_iff measurableSet_Ici).mpr hi
  apply (hI.const_mul C⁻¹).mono hm.aestronglyMeasurable
  filter_upwards [] with t
  by_cases ht : b < t
  · have hp : 0 < t := lt_of_le_of_lt hb ht
    rw [if_pos ht, heq t hp.le, indicator_of_mem (show t ∈ Ici (0 : Real) from hp.le)]
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    rw [abs_of_nonneg (div_nonneg ENNReal.toReal_nonneg hC.le)]
    rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hC.le) ENNReal.toReal_nonneg)]
    have hle := ENNReal.toReal_mono (hfin t hp)
      (measure_mono (Ioi_subset_Ioi (show t ≤ t+a by linarith)) : Pi (Ioi (t+a)) ≤ Pi (Ioi t))
    rw [div_eq_mul_inv, mul_comm C⁻¹]
    exact mul_le_mul_of_nonneg_right hle (inv_nonneg.mpr hC.le)
  · rw [if_neg ht, norm_zero]
    exact norm_nonneg _
