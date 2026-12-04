-- Prove2me | solution 1 for admissibleLocalTimePreservedByMeasureCompletionV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T14:37:35.84919+00:00
-- url     : https://prove2.me/submissions/da3e1df8-1a1c-4e21-b8f7-63820d42e0d7

import Mathlib
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
open MeasureTheory Filter Set ProbabilityTheory Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    {Omega : Type} [m : MeasurableSpace Omega]
    (P : Measure Omega) (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real) (L : NNReal → Omega → NNReal)
    (h : IsAdmissibleLocalTimeAtMaximum P F X L) :
    IsAdmissibleLocalTimeAtMaximum P.completion
      (fun t => (show MeasurableSpace (NullMeasurableSpace Omega P) from F t))
      (fun t (w : NullMeasurableSpace Omega P) => X t w)
      (fun t (w : NullMeasurableSpace Omega P) => L t w) := by
  obtain ⟨hF,hRC,hLm,hShape,hNotZero,hReg,hCont,hMarked⟩ := h
  have hle : m ≤ (inferInstance : MeasurableSpace (NullMeasurableSpace Omega P)) :=
    fun _ hs => hs.nullMeasurableSet
  refine ⟨⟨hF.1,fun t => (hF.2 t).trans hle⟩,hRC,hLm,hShape,hNotZero,hReg,hCont,?_⟩
  intro hi
  obtain ⟨rate,hRate,M,hM,hTail,hIID,hInd,hPath⟩ := hMarked hi
  exact ⟨rate,hRate,fun i (w : NullMeasurableSpace Omega P) => M i w,
    fun i B hB => (hM i hB).nullMeasurableSet,hTail,hIID,hInd,hPath⟩
