-- Prove2me | solution 1 for Kyprianou.Ch06.jointExponentialTailMarginalsV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T12:43:21.820273+00:00
-- url     : https://prove2.me/submissions/b0f0a1eb-dfc8-4d33-8a95-bc538f9a17db

import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Analysis.SpecialFunctions.Exp

open MeasureTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false

/-- A joint exponential upper-tail formula determines both marginal tails and their factorisation. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (f g : Omega → WithTop NNReal)
    (hf : AEMeasurable f P) (hg : AEMeasurable g P)
    (a b : Real)
    (h : ∀ s t : NNReal,
      P {w | (s : WithTop NNReal) < f w ∧ (t : WithTop NNReal) < g w} =
        ENNReal.ofReal (Real.exp (-(a * (s : Real)))) *
        ENNReal.ofReal (Real.exp (-(b * (t : Real))))) :
    (∀ s : NNReal, P {w | (s : WithTop NNReal) < f w} =
      ENNReal.ofReal (Real.exp (-(a * (s : Real))))) ∧
    (∀ t : NNReal, P {w | (t : WithTop NNReal) < g w} =
      ENNReal.ofReal (Real.exp (-(b * (t : Real))))) ∧
    (∀ s t : WithTop NNReal,
      P {w | s < f w ∧ t < g w} =
        P {w | s < f w} * P {w | t < g w}) := by
  have hpos : ∀ᵐ w ∂P, (0 : WithTop NNReal) < f w ∧ (0 : WithTop NNReal) < g w := by
    change (f ⁻¹' Ioi (0 : WithTop NNReal) ∩ g ⁻¹' Ioi (0 : WithTop NNReal)) ∈ ae P
    apply (mem_ae_iff_prob_eq_one₀
      ((hf.nullMeasurableSet_preimage (measurableSet_Ioi (a := (0 : WithTop NNReal)))).inter
        (hg.nullMeasurableSet_preimage measurableSet_Ioi))).2
    change P {w | (0 : WithTop NNReal) < f w ∧ (0 : WithTop NNReal) < g w} = 1
    simpa using h 0 0
  have hfst : ∀ s : NNReal, P {w | (s : WithTop NNReal) < f w} =
      ENNReal.ofReal (Real.exp (-(a * (s : Real)))) := by
    intro s
    calc
      _ = P {w | (s : WithTop NNReal) < f w ∧ (0 : WithTop NNReal) < g w} := by
        apply measure_congr
        filter_upwards [hpos] with w hw
        apply propext
        change ((s : WithTop NNReal) < f w) ↔ ((s : WithTop NNReal) < f w ∧ 0 < g w)
        simp [hw.2]
      _ = _ := by simpa using h s 0
  have hsnd : ∀ t : NNReal, P {w | (t : WithTop NNReal) < g w} =
      ENNReal.ofReal (Real.exp (-(b * (t : Real)))) := by
    intro t
    calc
      _ = P {w | (0 : WithTop NNReal) < f w ∧ (t : WithTop NNReal) < g w} := by
        apply measure_congr
        filter_upwards [hpos] with w hw
        apply propext
        change ((t : WithTop NNReal) < g w) ↔ (0 < f w ∧ (t : WithTop NNReal) < g w)
        simp [hw.1]
      _ = _ := by simpa using h 0 t
  refine ⟨hfst, hsnd, ?_⟩
  intro s t
  induction s using WithTop.recTopCoe <;> induction t using WithTop.recTopCoe
  · simp
  · simp
  · simp
  · rw [h, hfst, hsnd]
