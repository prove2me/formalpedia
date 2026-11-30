-- Prove2me | solution 1 for Kyprianou.Ch05.exponentialTailIntegralBound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T23:58:28.573809+00:00
-- url     : https://prove2.me/submissions/7d005a69-4a6a-4234-a02b-625f5d3c3011

import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
import Theorems.hex_4b.hex_4e.Thm_Kyprianou_Ch05_exponentialTailPointwiseBound
open MeasureTheory Set
open scoped ENNReal
open Kyprianou.Ch05
set_option autoImplicit false

/-- Integrate the pointwise exponential tail bound. -/
theorem solution (U : Measure Real) (theta s delta : Real) (ht : s ≤ theta) :
    (∫⁻ z in Ioi delta, ENNReal.ofReal (Real.exp (-theta*z)) ∂U) ≤
      ENNReal.ofReal (Real.exp (-(theta-s)*delta))*positiveLaplace U s := by
  let c := ENNReal.ofReal (Real.exp (-(theta-s)*delta))
  calc
    (∫⁻ z in Ioi delta, ENNReal.ofReal (Real.exp (-theta*z)) ∂U)
      ≤ ∫⁻ z in Ioi delta, c * ENNReal.ofReal (Real.exp (-s*z)) ∂U := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
        dsimp [c]
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
        exact ENNReal.ofReal_le_ofReal
          (exponentialTailPointwiseBound theta s delta z ht hz.le)
    _ = c * ∫⁻ z in Ioi delta, ENNReal.ofReal (Real.exp (-s*z)) ∂U := by
        apply lintegral_const_mul
        fun_prop
    _ ≤ c * positiveLaplace U s := by
        unfold positiveLaplace
        gcongr
        exact Measure.restrict_le_self
