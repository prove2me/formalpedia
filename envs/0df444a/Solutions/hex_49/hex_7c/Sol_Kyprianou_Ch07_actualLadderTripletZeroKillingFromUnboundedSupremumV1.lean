-- Prove2me | solution 1 for Kyprianou.Ch07.actualLadderTripletZeroKillingFromUnboundedSupremumV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-04T16:21:20.033223+00:00
-- url     : https://prove2.me/submissions/f8e52eb5-29f3-41ec-86d6-61c8e849e5b4

import Mathlib
import Theorems.hex_87.hex_32.Thm_Kyprianou_Ch06_WorkerC_ladderUnboundedSupremumLaw
import Theorems.hex_9f.hex_14.Thm_actualNormalizedComplexLaddersYieldVigonTailAndPositiveRenewalBandV1
open MeasureTheory Set Filter Kyprianou.Ch05 Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- An actual ladder of an unbounded supremum has zero killing. -/
theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Ω) (X : NNReal → Ω → ℝ)
    (L : NNReal → Ω → NNReal)
    (hX : IsRealLevyProcess P X)
    (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hC : ∀ (t : NNReal) (A : Set Ω), P A = 0 → MeasurableSet[F t] A)
    (hA : ∀ t : NNReal, Measurable[F t] (X t))
    (hI : ∀ (s : NNReal) (k : Nat) (times : Fin k → NNReal)
      (A : Fin k → Set ℝ) (B : Set Ω),
      (∀ i, MeasurableSet (A i)) → MeasurableSet[F s] B →
      P {w | w ∈ B ∧ ∀ i, X (s+times i) w - X s w ∈ A i} =
        P B * P {w | ∀ i, X (times i) w ∈ A i})
    (hUnb : P {w | BddAbove (range (fun t : NNReal => X t w))} = 0)
    (ku : ℂ → ℂ → ℂ)
    (hKU : ∀ (a z : ℂ), 0 ≤ a.re → 0 ≤ z.re → ∀ r : NNReal,
      (∫ w, let t := inverseLocalTime L r w
        if t = ⊤ then (0:ℂ) else Complex.exp (-(a *
          (↑((t.untopD 0 : NNReal) : ℝ) : ℂ) +
          z * (↑(runningMaximum X (t.untopD 0) w) : ℂ))) ∂P) =
        Complex.exp (-(↑(r : ℝ) : ℂ)*ku a z))
    (η d : ℝ) (ν : Measure ℝ) (φ : ℝ → ℝ)
    (hT : IsKilledLaplaceTriplet η d ν φ)
    (hφ : ∀ q : ℝ, 0 ≤ q → ku 0 (q:ℂ) = (φ q:ℂ)) :
    η = 0 := by
  have h := (Kyprianou.Ch06.WorkerC.ladderUnboundedSupremumLaw
    P F X L hX hL hC hA hI hUnb).1
  have he := hKU 0 0 (by simp) (by simp) 1
  have hi : (∫ w, (if inverseLocalTime L 1 w = ⊤ then (0:ℂ)
      else 1) ∂P) = 1 := by
    trans ∫ _w : Ω, (1:ℂ) ∂P
    · apply integral_congr_ae
      filter_upwards [h] with w hw
      simp [hw 1]
    · simp
  simp only [zero_mul,add_zero,neg_zero,Complex.exp_zero,NNReal.coe_one,
    Complex.ofReal_one,neg_mul,one_mul] at he
  rw [hi] at he
  have hz : ku 0 0 = (φ 0:ℂ) := by simpa using hφ 0 le_rfl
  rw [hz,← Complex.ofReal_neg,← Complex.ofReal_exp] at he
  have hr : Real.exp (-φ 0) = 1 := by exact_mod_cast he.symm
  have hzero : φ 0 = 0 := by
    have hq := Real.exp_injective (hr.trans Real.exp_zero.symm)
    linarith
  have hh := hT.2.2.2.2 0 le_rfl
  simp [hzero] at hh
  linarith
