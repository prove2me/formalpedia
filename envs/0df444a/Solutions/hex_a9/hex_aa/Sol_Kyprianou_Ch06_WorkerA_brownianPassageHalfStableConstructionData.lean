-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerA.brownianPassageHalfStableConstructionData
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T14:36:03.115134+00:00
-- url     : https://prove2.me/submissions/36abadbb-a7dc-470a-8eea-7f7220f6e7f3

import Theorems.hex_c0.hex_0d.Thm_Kyprianou_Ch01_brownianPassageHalfStableLevyProcessZeroBoundaryV2
import Theorems.hex_f6.hex_9d.Thm_Kyprianou_Ch01_brownianFirstPassageCharacteristicComplexSqrtPublic
import Theorems.hex_0c.hex_c4.Thm_Kyprianou_Ch01_zeroBoundaryPassageClockMeasurableV1
import Theorems.hex_fd.hex_b5.Thm_Kyprianou_Ch02_levyMonotoneOfNonnegativeMarginalsV1
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false

/-- The Brownian first-passage clock with its exact joint construction data. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (B : NNReal → Omega → Real)
    (hB : Kyprianou.Ch01.IsLinearBrownian P B 1 0)
    (hMeas : ∀ t, Measurable (B t))
    (hContinuous : ∀ w, Continuous (fun t => B t w)) :
    ∃ T : NNReal → Omega → Real,
      IsLevyProcess T P ∧ (∀ t, Measurable (T t)) ∧
      (∀ w t, 0 ≤ T t w) ∧
      (∀ᵐ w ∂P, Monotone (fun t => T t w)) ∧
      (∀ (t : NNReal) (q : Real), 0 ≤ q →
        Integrable (fun w => Real.exp (-q * T t w)) P ∧
        (∫ w, Real.exp (-q * T t w) ∂P) =
          Real.exp (-(t : Real) * Real.sqrt (2*q))) ∧
      (∀ (t : NNReal) (xi : Real), charFun (P.map (T t)) xi =
        Complex.exp (-(t : Complex) * Complex.sqrt ((-2 : Complex)*Complex.I*(xi : Complex)))) := by
  let T : NNReal → Omega → Real := fun s w =>
    if s = 0 then 0 else match Kyprianou.Ch01.firstUpperPassage B (s : Real) w with
      | none => 0
      | some t => (t : Real)
  obtain ⟨_,hT,hLap⟩ :=
    Kyprianou.Ch01.brownianPassageHalfStableLevyProcessZeroBoundaryV2 P B hB hMeas hContinuous
  change IsLevyProcess T P at hT
  have hm (t : NNReal) : Measurable (T t) :=
    Kyprianou.Ch01.zeroBoundaryPassageClockMeasurableV1 B hMeas hContinuous t
  have hnon (w : Omega) (s : NNReal) : 0 ≤ T s w := by
    dsimp [T]
    split
    · exact le_rfl
    · split
      · exact le_rfl
      · exact NNReal.coe_nonneg _
  refine ⟨T,hT,hm,hnon,Kyprianou.Ch02.levyMonotoneOfNonnegativeMarginalsV1 P T hT
    (fun t => Eventually.of_forall fun w => hnon w t),?_,?_⟩
  · intro t q hq
    by_cases ht : t = 0
    · subst t
      simp [T]
    · exact hLap t q (pos_iff_ne_zero.mpr ht) hq
  · intro t xi
    by_cases ht : t = 0
    · subst t
      have he : P.map (T 0) = Measure.dirac 0 := by
        simp [T,Measure.map_const]
      rw [he]
      simp [charFun]
    · have h := Kyprianou.Ch01.brownianFirstPassageCharacteristicComplexSqrtPublic
        P B hB hMeas hContinuous (t : Real) (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht)) xi
      convert h using 1 <;> simp [T,ht]
      congr 2
