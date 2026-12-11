-- Prove2me | solution 1 for Kyprianou.Ch10.result_10_7_v3_clean3
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-11T20:04:51.06352+00:00
-- url     : https://prove2.me/submissions/e753e50a-f019-448d-a542-5e6318efdc5e

--
-- CLEAN RE-PUBLICATION, THIRD GENERATION (campaign round 59, route B6b).
-- Second generation card : Kyprianou.Ch10.result_10_7_v3_clean2
-- Original card          : Kyprianou.Ch10.result_10_7_v3_clean
-- Original proof         : submission 9a1d0b62-deb7-47da-a38c-0a3b656fc0d3 by WillR (see the second-generation card)
-- Same statement, same mathematics.  Two changes only:
--   (1) this card and its ancestors name the third generation, so that the
--       second-generation decomposition rows are not reproduced;
--   (2) the published preamble no longer names the ORIGINAL module of the
--       chapter-4 exercise45KLS driver.  It names the clean twin
--       (Kyprianou.Ch04.exercise45KLSCanonicalUniformDriverV1_clean), which is the
--       driver the proof actually uses.  The original carried the
--       false-as-typed children in its historical decomposition rows.
-- Attribution: the proof above is the work of WillR.
--

import Theorems.hex_76.hex_0b.Thm_Kyprianou_Ch10_LampertiRepair_actual_source_reverse_killed_path_law_all_positive_starts
import Theorems.hex_39.hex_03.Thm_Kyprianou_Ch10_ProgenyClock_original_population_exit_formulas_from_whole_stopped_law_clean3
import Definitions.hex_55.hex_12.Def_Kyprianou_Ch10_ProgenyExitRepairV3

set_option autoImplicit false

theorem solution :
    ∀ (Ω : Type) (m : MeasurableSpace Ω), letI : MeasurableSpace Ω := m
    ∀ (Y : Kyprianou.Ch10.CSBPRaw Ω) (T : Kyprianou.Ch10.Mechanism.Parameters),
      Kyprianou.Ch10.Bridges.progenyExitIdentitiesV3 Y T := by
  intro Ω m
  letI : MeasurableSpace Ω := m
  intro Y T
  apply Kyprianou.Ch10.ProgenyClock.original_population_exit_formulas_from_whole_stopped_law_clean3 Y T
  intro hB hM hR hID
  obtain ⟨D,mD,hD⟩ := Kyprianou.Ch10.LampertiRepair.actual_source_reverse_killed_path_law_all_positive_starts Y hB hM hR T hID
  letI : MeasurableSpace D := mD
  obtain ⟨X,ζ,hζ,hX,_,hExp,_,hLaw⟩ := hD
  exact ⟨D,mD,X,ζ,hζ,hX,hExp,hLaw⟩
