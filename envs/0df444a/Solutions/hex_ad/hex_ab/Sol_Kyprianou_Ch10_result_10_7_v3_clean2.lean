-- Prove2me | solution 1 for Kyprianou.Ch10.result_10_7_v3_clean2
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-11T19:36:30.935525+00:00
-- url     : https://prove2.me/submissions/1777d43d-7321-46ca-bea1-4716bfb34f90

--
-- CLEAN RE-PUBLICATION, SECOND GENERATION (campaign round 59, route B6b).
-- First generation card : Kyprianou.Ch10.result_10_7_v3_clean
-- Original card        : Kyprianou.Ch10.result_10_7_v3
-- Original proof       : submission 9a1d0b62-deb7-47da-a38c-0a3b656fc0d3 by WillR (2026-12-07T16:54:01.099085+00:00)
-- Same statement, same mathematics.  The only change: this card names its
-- children by their second-generation names, so that the historical
-- decomposition rows of the original cards - the rows that carried the
-- false-as-typed children - are not reproduced.
-- Attribution: the proof above is the work of WillR.
--

import Theorems.hex_76.hex_0b.Thm_Kyprianou_Ch10_LampertiRepair_actual_source_reverse_killed_path_law_all_positive_starts
import Theorems.hex_24.hex_b9.Thm_Kyprianou_Ch10_ProgenyClock_original_population_exit_formulas_from_whole_stopped_law_clean2
import Definitions.hex_55.hex_12.Def_Kyprianou_Ch10_ProgenyExitRepairV3

set_option autoImplicit false

theorem solution :
    ∀ (Ω : Type) (m : MeasurableSpace Ω), letI : MeasurableSpace Ω := m
    ∀ (Y : Kyprianou.Ch10.CSBPRaw Ω) (T : Kyprianou.Ch10.Mechanism.Parameters),
      Kyprianou.Ch10.Bridges.progenyExitIdentitiesV3 Y T := by
  intro Ω m
  letI : MeasurableSpace Ω := m
  intro Y T
  apply Kyprianou.Ch10.ProgenyClock.original_population_exit_formulas_from_whole_stopped_law_clean2 Y T
  intro hB hM hR hID
  obtain ⟨D,mD,hD⟩ := Kyprianou.Ch10.LampertiRepair.actual_source_reverse_killed_path_law_all_positive_starts Y hB hM hR T hID
  letI : MeasurableSpace D := mD
  obtain ⟨X,ζ,hζ,hX,_,hExp,_,hLaw⟩ := hD
  exact ⟨D,mD,X,ζ,hζ,hX,hExp,hLaw⟩
