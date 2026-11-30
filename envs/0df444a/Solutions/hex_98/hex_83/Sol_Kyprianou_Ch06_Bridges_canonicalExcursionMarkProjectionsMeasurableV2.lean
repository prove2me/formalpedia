-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.canonicalExcursionMarkProjectionsMeasurableV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T23:33:00.836308+00:00
-- url     : https://prove2.me/submissions/244265bb-72c9-4828-880a-15207f90df22

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Kyprianou.Ch06
set_option autoImplicit false

/-- The canonical mark sigma algebra makes all explicit mark coordinates measurable. -/
theorem solution :
    Measurable excursionLifetimeV2 ∧
    Measurable excursionDepthV2 ∧
    Measurable excursionTerminalHeightV2 := by
  have hv : Measurable (fun z : ExcursionMarkV2 => z.val) :=
    measurable_iff_comap_le.mpr le_rfl
  exact ⟨measurable_fst.comp (measurable_snd.comp hv),
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp hv)),
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp hv))⟩
