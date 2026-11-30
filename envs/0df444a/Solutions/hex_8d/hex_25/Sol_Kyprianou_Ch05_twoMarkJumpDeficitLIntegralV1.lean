-- Prove2me | solution 1 for Kyprianou.Ch05.twoMarkJumpDeficitLIntegralV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T20:42:44.090873+00:00
-- url     : https://prove2.me/submissions/724bf727-fa05-4dfd-80ac-181b0fec58cc

import Theorems.hex_a4.hex_4e.Thm_Kyprianou_Ch05_twoMarkJumpDeficitIntegralV1
import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_19.hex_f7.Def_Kyprianou_Ch05_ExponentialPassageMoments
open MeasureTheory Set Filter ProbabilityTheory Kyprianou.Ch05
open scoped ENNReal NNReal Topology Classical
set_option autoImplicit false
/-- The nonnegative Levy deficit transform has the stated real value. -/
theorem solution (d : Real) (Pi : Measure Real) (Phi : Real → Real)
    (h : IsKilledLaplaceTriplet 0 d Pi Phi) (q gamma : Real)
    (hg : 0 ≤ gamma) (hq : gamma < q) :
    (∫⁻ z, ENNReal.ofReal ((Real.exp (-gamma*z)-Real.exp (-q*z))/(q-gamma)) ∂Pi).toReal =
      (Phi q-Phi gamma)/(q-gamma)-d := by
  have hP : ∀ᵐ z ∂Pi, 0 < z := by
    rw [ae_iff]
    simp only [not_lt]
    change Pi (Iic 0) = 0
    exact h.2.2.1
  have he : Pi.restrict (Ioi (0 : Real)) = Pi :=
    Measure.restrict_eq_self_of_ae_mem hP
  rw [← he]
  rw [← integral_eq_lintegral_of_nonneg_ae]
  · exact twoMarkJumpDeficitIntegralV1 d Pi Phi h q gamma hg hq
  · filter_upwards [ae_restrict_mem (μ := Pi) measurableSet_Ioi] with z hz
    exact div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hq.le) (show 0 < z from hz).le)))
      (sub_nonneg.mpr hq.le)
  · exact (by fun_prop : Measurable (fun z : Real =>
      (Real.exp (-gamma*z)-Real.exp (-q*z))/(q-gamma))).aestronglyMeasurable
