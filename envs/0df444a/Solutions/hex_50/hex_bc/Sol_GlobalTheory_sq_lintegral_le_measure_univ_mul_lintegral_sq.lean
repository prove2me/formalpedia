-- Prove2me | solution 1 for GlobalTheory.sq_lintegral_le_measure_univ_mul_lintegral_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T13:32:48.609479+00:00
-- url     : https://prove2.me/submissions/ccc9d685-b020-4b76-b27a-c8907398b904

import Mathlib
import Definitions.hex_98.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlowDerivativeIntegralByParts

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ENNReal
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {X : Type} [MeasurableSpace X] (ν : Measure X)
    {h : X → ℝ≥0∞} (hh : AEMeasurable h ν) :
    (∫⁻ y, h y ∂ν) ^ 2 ≤ ν Set.univ * ∫⁻ y, h y ^ 2 ∂ν := by
  have H := ENNReal.lintegral_mul_le_Lp_mul_Lq ν Real.HolderConjugate.two_two
    (f := fun _ => 1) (g := h) aemeasurable_const hh
  simp only [Pi.mul_apply, one_mul, ENNReal.one_rpow, lintegral_const, one_mul, ENNReal.rpow_two] at H
  have e2 : ∀ a : ℝ≥0∞, (a ^ (1 / 2 : ℝ)) ^ 2 = a := fun a => by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  refine (pow_le_pow_left' H 2).trans (le_of_eq ?_)
  rw [mul_pow, e2, e2, one_pow, one_mul]
end GlobalTheory
