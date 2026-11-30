-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.stoppedInformationCharacterisation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T13:30:37.668131+00:00
-- url     : https://prove2.me/submissions/cdabda41-4a34-4f0c-9049-ceadcb083f01

import Definitions.hex_3f.hex_dc.Def_Kyprianou_Ch06_ContinuousLocalTimeAtMaximum
open MeasureTheory Set
open scoped NNReal
set_option autoImplicit false
open Kyprianou.Ch06

theorem solution {Ω : Type} (F : NNReal → MeasurableSpace Ω)
    (T : Ω → WithTop NNReal) (hT : IsStopTime F T) (A : Set Ω) :
    @MeasurableSet Ω (InformationAtStop F T) A ↔
      ∀ t : NNReal, @MeasurableSet Ω (F t) (A ∩ {w | T w ≤ (t : WithTop NNReal)}) := by
  constructor
  · intro h
    unfold InformationAtStop at h
    induction h with
    | basic s hs => exact hs
    | empty => intro t; simp
    | compl s hs ih =>
      intro t
      have he : sᶜ ∩ {w | T w ≤ (t : WithTop NNReal)} =
          {w | T w ≤ (t : WithTop NNReal)} \ (s ∩ {w | T w ≤ (t : WithTop NNReal)}) := by
        ext w
        simp only [mem_inter_iff,mem_compl_iff,mem_diff,mem_ofPred_eq]
        tauto
      rw [he]
      exact (hT t).diff (ih t)
    | iUnion s hs ih =>
      intro t
      rw [Set.iUnion_inter]
      exact MeasurableSet.iUnion (fun n => ih n t)
  · intro h
    exact MeasurableSpace.measurableSet_generateFrom h
