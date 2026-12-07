-- Prove2me | solution 1 for Kyprianou.Ch10.Round13.progeny_exit_events_disjoint
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-06T23:30:11.680827+00:00
-- url     : https://prove2.me/submissions/a2669443-5bed-4913-ac6b-c2cc8430d40e

import Definitions.hex_55.hex_12.Def_Kyprianou_Ch10_ProgenyExitRepairV3

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped NNReal ENNReal
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (extinction upcross)
-- CARD-PREAMBLE-END

/-- The two exit events of Theorem 10.7 are disjoint: the upper exit upcrosses
strictly before extinction, and the lower exit goes extinct no later than the
upcrossing, so no path carries both events. -/
theorem solution :
    ∀ {Ω : Type} [MeasurableSpace Ω] (Y : Kyprianou.Ch10.CSBPRaw Ω) (a : Kyprianou.Ch10.Time)
      (ω : Ω),
      (Kyprianou.Ch10.StageD.upcross Y a ω < Kyprianou.Ch10.StageD.extinction Y ω) →
      ω ∈ Kyprianou.Ch10.Bridges.LowerProgenyExitV3 Y a → False := by
  intro Ω _ Y a ω h1 h2
  rcases h2 with ⟨h2, -⟩
  exact (not_lt_of_ge h2) h1
