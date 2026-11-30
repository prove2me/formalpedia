-- Prove2me | solution 1 for Kyprianou.Ch05.stableComplementaryBetaENNRealV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:04:56.796891+00:00
-- url     : https://prove2.me/submissions/87a4a60d-ba03-439c-aca7-03aa76ad131d

import Theorems.hex_9c.hex_19.Thm_Kyprianou_Ch05_stableComplementaryBetaRealV1
import Mathlib
open MeasureTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Nonnegative complementary beta integral normalisation. -/
theorem solution (alpha : Real) (ha : 0 < alpha) (hb : alpha < 1) :
    (∫⁻ r in Ioo (0 : Real) 1,
      ENNReal.ofReal (r ^ (-alpha) * (1-r) ^ (alpha-1)) ∂volume) =
        ENNReal.ofReal (Real.Gamma (1-alpha) * Real.Gamma alpha) := by
  let f : Real → Real := fun r => r ^ (-alpha) * (1-r) ^ (alpha-1)
  let g : Real → Complex := fun r =>
    (r : Complex) ^ (((1-alpha : Real) : Complex)-1) *
      (1-(r : Complex)) ^ ((alpha : Complex)-1)
  have hs : 0 < (((1-alpha : Real) : Complex)).re := by simpa using sub_pos.mpr hb
  have ht : 0 < (alpha : Complex).re := by simpa using ha
  have hg : IntervalIntegrable g volume 0 1 := Complex.betaIntegral_convergent hs ht
  have hgi : IntegrableOn g (Ioo (0 : Real) 1) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hg
  have hf : IntegrableOn f (Ioo (0 : Real) 1) := by
    apply hgi.re.congr
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with r hr
    have he : (f r : Complex) = g r := by
      dsimp [f,g]
      rw [Complex.ofReal_mul, Complex.ofReal_cpow hr.1.le,
        Complex.ofReal_cpow (sub_nonneg.mpr hr.2.le)]
      push_cast
      congr 2 <;> ring
    rw [← he]
    rfl
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo (0 : Real) 1)] f := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with r hr
    exact mul_nonneg (Real.rpow_nonneg hr.1.le _)
      (Real.rpow_nonneg (sub_nonneg.mpr hr.2.le) _)
  change (∫⁻ r in Ioo (0 : Real) 1, ENNReal.ofReal (f r) ∂volume) = _
  rw [← ofReal_integral_eq_lintegral_ofReal hf hnn,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  rw [show (∫ r in (0 : Real)..1, f r) = _ from
    Kyprianou.Ch05.stableComplementaryBetaRealV1 alpha ha hb]
