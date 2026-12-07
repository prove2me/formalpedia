-- Prove2me | solution 1 for Kyprianou.Ch10.ProgenyClock.finite_lower_progeny_exit_iff_total_finite_and_no_upper_exit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T17:25:01.702191+00:00
-- url     : https://prove2.me/submissions/9d02b33c-f80f-4495-8030-e6896109a8b2

import Theorems.hex_4f.hex_2c.Thm_Kyprianou_Ch10_ProgenyClock_stopped_progeny_at_extinction_eq_total
import Definitions.hex_55.hex_12.Def_Kyprianou_Ch10_ProgenyExitRepairV3

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (extinction upcross)
open Kyprianou.Ch10.Bridges (stoppedProgenyV3 LowerProgenyExitV3)

theorem solution
    {Ω : Type*} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (w : Ω) (a : Time)
    (hAbs : ∀ s t : Time, s ≤ t → Y.process s w = 0 → Y.process t w = 0) :
    w ∈ LowerProgenyExitV3 Y a ↔ (¬ upcross Y a w < extinction Y w) ∧
      Progeny.total Y.process w < ⊤ := by
  change (extinction Y w ≤ upcross Y a w ∧
    stoppedProgenyV3 Y w (extinction Y w) < ⊤) ↔ _
  rw [Kyprianou.Ch10.ProgenyClock.stopped_progeny_at_extinction_eq_total Y w hAbs, not_lt]
