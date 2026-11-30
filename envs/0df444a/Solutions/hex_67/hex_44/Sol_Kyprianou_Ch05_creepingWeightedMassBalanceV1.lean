-- Prove2me | solution 1 for Kyprianou.Ch05.creepingWeightedMassBalanceV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T17:07:32.193112+00:00
-- url     : https://prove2.me/submissions/ac8b8d78-fa9c-49fc-a4d1-12ee0a430df1

import Theorems.hex_dc.hex_86.Thm_AvramDividend_Classical_positiveLIntegral_exp_neg_mul_Ioi
import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Set Topology Kyprianou.Ch05
open scoped Classical Topology
/-- Multiply pointwise mass conservation by the positive Laplace weight and integrate, using measurable creeping and cumulative killing terms. -/
theorem solution
    (U : Measure ℝ) (c j : ℝ → ENNReal) (eta θ : ℝ)
    (hc : Measurable c) (hθ : 0 < θ)
    (h : ∀ x : ℝ, 0 < x → c x + j x + ENNReal.ofReal eta * U (Iic x) = 1) :
    (∫⁻ x in Ioi (0 : ℝ), c x * ENNReal.ofReal (Real.exp (-θ*x))) +
      ((∫⁻ x in Ioi (0 : ℝ), j x * ENNReal.ofReal (Real.exp (-θ*x))) +
       (∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal eta * U (Iic x) *
         ENNReal.ofReal (Real.exp (-θ*x)))) =
      ENNReal.ofReal (1/θ) := by
  let M := volume.restrict (Ioi (0 : ℝ))
  let w : ℝ → ENNReal := fun x => ENNReal.ofReal (Real.exp (-θ*x))
  let k : ℝ → ENNReal := fun x => ENNReal.ofReal eta * U (Iic x)
  have hw : Measurable w := by dsimp [w]; fun_prop
  have hmono : Monotone (fun x : ℝ => U (Iic x)) := fun a b hab => measure_mono (Iic_subset_Iic.mpr hab)
  have hk : Measurable k := measurable_const.mul hmono.measurable
  have he : (∫⁻ x, c x*w x + (k x*w x + j x*w x) ∂M) = ∫⁻ x, w x ∂M := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
    have h' := congrArg (fun t : ENNReal => t*w x) (h x hx)
    simpa only [add_mul,one_mul,add_assoc,add_left_comm,add_comm,k] using h'
  have hcw : Measurable (fun x => c x*w x) := hc.mul hw
  have hkw : Measurable (fun x => k x*w x) := hk.mul hw
  rw [lintegral_add_left hcw,lintegral_add_left hkw] at he
  have ht := AvramDividend.Classical.positiveLIntegral_exp_neg_mul_Ioi θ 0 hθ
  simp only [mul_zero,Real.exp_zero] at ht
  rw [← ht]
  simpa only [M,w,k,add_assoc,add_comm,add_left_comm] using he
