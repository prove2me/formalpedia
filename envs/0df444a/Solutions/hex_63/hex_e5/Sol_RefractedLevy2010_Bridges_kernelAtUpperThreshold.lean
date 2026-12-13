-- Prove2me | solution 1 for RefractedLevy2010.Bridges.kernelAtUpperThreshold
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T14:01:43.574685+00:00
-- url     : https://prove2.me/submissions/d9022c90-ca28-4dee-9460-791564adc126

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section

theorem solution (W V : ℝ → ℝ) (δ a x y : ℝ) (hxa : x ≤ a)
    (hV : ∀ t < 0, V t = 0) :
    w W V δ a x y = W (x-y) ∧
    (y < a → kernel W V δ a x y = W (x-y)) := by
  have hZero : (∫ s in a..x,V (x-s)*deriv W (s-y)) = 0 := by
    rw [intervalIntegral.integral_of_ge hxa]
    have he : (∫ s in Ioc x a,V (x-s)*deriv W (s-y)) = 0 := by
      calc
        _ = ∫ s in Ioc x a,(0 : ℝ) := setIntegral_congr_fun measurableSet_Ioc (fun s hs => by
          change V (x-s)*deriv W (s-y) = 0
          rw [hV _ (sub_neg.mpr hs.1),zero_mul])
        _ = 0 := by simp
    rw [he,neg_zero]
  have hw : w W V δ a x y = W (x-y) := by rw [w,hZero,mul_zero,add_zero]
  exact ⟨hw,fun hy => by rw [kernel,if_neg hy.not_ge,hw]⟩
