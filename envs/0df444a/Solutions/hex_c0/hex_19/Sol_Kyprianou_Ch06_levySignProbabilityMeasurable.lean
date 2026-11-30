-- Prove2me | solution 1 for Kyprianou.Ch06.levySignProbabilityMeasurable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T15:36:59.107944+00:00
-- url     : https://prove2.me/submissions/1a473c37-d013-4ebe-bf46-c91b4a0bd4f5

import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
open MeasureTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Sign probabilities of an a.s. right-continuous process are measurable
in time, even when its original version is not jointly measurable. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (hX : ∀ t, Measurable (X t))
    (hRC : ∀ᵐ w ∂P, ∀ t, ContinuousWithinAt (fun s => X s w) (Ici t) t)
    (B : Set Real) (hB : MeasurableSet B) :
    Measurable (fun t : Real => P {w | X t.toNNReal w ∈ B}) := by
  classical
  let A : Set Omega := {w | ¬ ∀ t, ContinuousWithinAt (fun s => X s w) (Ici t) t}
  have hA : P A=0 := by simpa [A,ae_iff] using hRC
  obtain ⟨C,hAC,hC,hPC⟩ := exists_measurable_superset P A
  have hPC0 : P C=0 := hPC.trans hA
  let Y (t : NNReal) (w : Omega) : Real := if w∈C then 0 else X t w
  have hY (t : NNReal) : Measurable (Y t) := measurable_const.ite hC (hX t)
  have hYR (w : Omega) (t : NNReal) : ContinuousWithinAt (fun s => Y s w) (Ici t) t := by
    by_cases hw : w∈C
    · simpa [Y,hw] using (continuousWithinAt_const : ContinuousWithinAt (fun _ : NNReal => (0:Real)) (Ici t) t)
    · have hp : ∀ u, ContinuousWithinAt (fun s => X s w) (Ici u) u := by
        by_contra hn
        exact hw (hAC hn)
      simpa [Y,hw] using hp t
  have hj := AvramDividend.Classical.rightContinuous_measurable_sections_joint_evaluation Y hY hYR
  have htime : Measurable (fun t : Real => t.toNNReal) := by fun_prop
  have hJ : Measurable (fun z : Real × Omega => Y z.1.toNNReal z.2) :=
    hj.comp ((htime.comp measurable_fst).prodMk measurable_snd)
  have hm : MeasurableSet {z : Real × Omega | Y z.1.toNNReal z.2 ∈ B} := hJ hB
  have hfun : Measurable (fun t : Real => P {w | Y t.toNNReal w ∈ B}) :=
    measurable_measure_prodMk_left hm
  have he (t : Real) : P {w | X t.toNNReal w∈B} = P {w | Y t.toNNReal w∈B} := by
    apply measure_congr
    have hAE : ∀ᵐ w ∂P, w∉C := by simpa [ae_iff] using hPC0
    filter_upwards [hAE] with w hw
    apply propext
    change X t.toNNReal w∈B ↔ Y t.toNNReal w∈B
    simp [Y,hw]
  simpa only [← he] using hfun
