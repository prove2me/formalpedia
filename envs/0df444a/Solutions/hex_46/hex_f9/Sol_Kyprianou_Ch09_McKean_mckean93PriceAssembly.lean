-- Prove2me | solution 1 for Kyprianou.Ch09.McKean.mckean93PriceAssembly
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T04:22:51.545959+00:00
-- url     : https://prove2.me/submissions/7275fcca-a415-4166-bc0e-e0b05d4663b4

import Definitions.hex_c9.hex_41.Def_Kyprianou_Ch09_SourceMcKean
import Theorems.hex_8c.hex_28.Thm_Kyprianou_Ch09_stageC_result_9_2_v2
import Theorems.hex_d8.hex_a3.Thm_Kyprianou_Ch09_McKean_mckeanActualKilledInfimum
import Theorems.hex_15.hex_9b.Thm_Kyprianou_Ch09_McKean_mckeanCandidateInfimumEnvelope
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch09.B1
open scoped NNReal
set_option autoImplicit false

/-- Exact option-price assembly from the two signed lower-passage scale
coefficients, preserving immediate exercise at and below the threshold. -/
theorem solution {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure E) [IsProbabilityMeasure ν]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (e : E → WithTop ℝ≥0)
    (q K : ℝ) (ψ W : ℝ → ℝ)
    (hX : SourceModel P X F) (he : AEMeasurable e ν)
    (hK : 0 < K) (hDomain : McKeanDomain P ν X q e)
    (d₀ d₁ : ℝ) :
    let m := killedInfimumMoment P ν X e
    let z := Real.log (K*m)
    let W₁ := fun y => Real.exp (-y) * W y
    let A := fun y => scaleZ q W y
    let B := fun y => scaleZ (q-ψ 1) W₁ y
    m*d₁=d₀ →
    (∀ x : ℝ, z < x →
      let τ := firstStrictBelow (fun t w => x + X t w) z
      (∫ w, stoppedGain X (putGain K) q x (fun _ => 0) τ w ∂P) =
        K*(A (x-z)-d₀*W (x-z)) - Real.exp x*(B (x-z)-d₁*W₁ (x-z))) →
    0 < m ∧ ∀ x : ℝ, optionValue P F X (putGain K) q x (fun _ => 0) =
      K*A (x-z)-Real.exp x*B (x-z) := by
  intro m z W₁ A B hCoeff hAbove
  have h92 := Kyprianou.Ch09.stageC_result_9_2_v2 P ν F X e q K hX he hK hDomain
  have hm : 0 < m := h92.1
  have hm₁ : m ≤ 1 := h92.2.1
  have hE : Real.exp z = K*m := Real.exp_log (mul_pos hK hm)
  refine ⟨hm,?_⟩
  intro x
  obtain ⟨_,hVal,hStop⟩ := h92.2.2 x
  by_cases hx : x ≤ z
  · obtain ⟨hI,hI₀⟩ := Kyprianou.Ch09.McKean.mckeanActualKilledInfimum P ν F X e q K hX he hK hDomain
    have hTouch := (Kyprianou.Ch09.McKean.mckeanCandidateInfimumEnvelope (P.prod ν)
      (fun p : Ω × E => pathInfAt X (e p.2) p.1) hI hI₀ K hK).2.2.2.2.1
    change ∀ y : ℝ, y ≤ z → mckeanPutFormula P ν X e K y = putGain K y at hTouch
    have hxK : Real.exp x ≤ K := by
      calc
        _ ≤ Real.exp z := Real.exp_le_exp.mpr hx
        _ = K*m := hE
        _ ≤ K*1 := mul_le_mul_of_nonneg_left hm₁ hK.le
        _ = K := mul_one _
    rw [hVal, hTouch _ hx]
    simp [putGain, A,B,scaleZ,max_eq_right (sub_nonpos.mpr hx),max_eq_left (sub_nonneg.mpr hxK)]
  · rw [hStop]
    have hh := hAbove x (lt_of_not_ge hx)
    change (∫ w, stoppedGain X (putGain K) q x (fun _ => 0)
      (firstStrictBelow (fun t w => x + X t w) z) w ∂P) = _ at hh
    change (∫ w, stoppedGain X (putGain K) q x (fun _ => 0)
      (firstStrictBelow (fun t w => x + X t w) z) w ∂P) = _
    rw [hh]
    have hExp : Real.exp x * Real.exp (-(x-z)) = K*m := by
      rw [← Real.exp_add, show x + -(x-z) = z by ring, hE]
    dsimp only [W₁]
    have hc := congrArg (fun y => K*y*W (x-z)) hCoeff
    linear_combination hc + d₁ * W (x-z) * hExp
