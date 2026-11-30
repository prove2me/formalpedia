-- Prove2me | solution 1 for Kyprianou.Ch05.smallPrelevelLargeOvershootKernelLowerV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:47:26.343793+00:00
-- url     : https://prove2.me/submissions/fb9a55d8-c208-4744-a94d-bf382ae3bf8d

import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Probability.ConditionalProbability
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter ProbabilityTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05

/-- Lower bound for small pre-crossing level and large overshoot. -/
theorem solution (U Pi : Measure Real) (x a m : Real)
    (hx : 0 < x) (ha : 0 ≤ a) (ha1 : a ≤ 1) (hm : 0 < m) :
    U (Icc 0 (a*x)) * Pi (Ioi ((1+m)*x)) ≤
      jumpPotentialKernel U Pi x (Ioi (m*x)) (Icc ((1-a)*x) x) := by
  classical
  let f : Real → Real → ENNReal := fun v z =>
    if z-(x-v) ∈ Ioi (m*x) ∧ x-v ∈ Icc ((1-a)*x) x then 1 else 0
  have hax : a*x ≤ x := by nlinarith
  have hsub : Icc 0 (a*x) ⊆ Icc 0 x := fun _ hv => ⟨hv.1,hv.2.trans hax⟩
  have hi (v : Real) (hv : v ∈ Icc 0 (a*x)) :
      Pi (Ioi ((1+m)*x)) ≤ ∫⁻ z in Ioi (x-v), f v z ∂Pi := by
    have hzsub : Ioi ((1+m)*x) ⊆ Ioi (x-v) := by
      intro z hz
      change x-v < z
      have hz' : (1+m)*x < z := hz
      nlinarith [hv.1]
    rw [← setLIntegral_one]
    calc
      _ ≤ ∫⁻ z in Ioi ((1+m)*x), f v z ∂Pi := by
        apply setLIntegral_mono' measurableSet_Ioi
        intro z hz
        have hz' : (1+m)*x < z := hz
        have hb : x-v ∈ Icc ((1-a)*x) x := ⟨by linarith [hv.2],by linarith [hv.1]⟩
        have hA : z-(x-v) ∈ Ioi (m*x) := by
          change m*x < z-(x-v)
          nlinarith [hv.1]
        rw [show f v z = 1 by exact if_pos ⟨hA,hb⟩]
      _ ≤ _ := lintegral_mono' (Measure.restrict_mono_set Pi hzsub) le_rfl
  calc
    _ = ∫⁻ v in Icc 0 (a*x), Pi (Ioi ((1+m)*x)) ∂U := by
      rw [setLIntegral_const,mul_comm]
    _ ≤ ∫⁻ v in Icc 0 (a*x), ∫⁻ z in Ioi (x-v), f v z ∂Pi ∂U :=
      setLIntegral_mono' measurableSet_Icc hi
    _ ≤ ∫⁻ v in Icc 0 x, ∫⁻ z in Ioi (x-v), f v z ∂Pi ∂U :=
      lintegral_mono' (Measure.restrict_mono_set U hsub) le_rfl
    _ = _ := by
      unfold jumpPotentialKernel
      apply lintegral_congr
      intro v
      apply lintegral_congr
      intro z
      by_cases h : z-(x-v) ∈ Ioi (m*x) ∧ x-v ∈ Icc ((1-a)*x) x
      · simp only [f,if_pos h]
      · simp only [f,if_neg h]
