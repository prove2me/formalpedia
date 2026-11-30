-- Prove2me | solution 1 for Eden.frequency_periodic_asymptotic_isGreatest
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T15:04:22.40605+00:00
-- url     : https://prove2.me/submissions/40d71c6a-93bd-4921-8e23-8ce0598ad548

import Definitions.hex_a7.hex_e9.Def_Eden_FrequencyDimensions
import Definitions.hex_df.hex_1d.Def_Eden_FrequencyAttractor
import Definitions.hex_1c.hex_00.Def_Eden_FrequencyUniqueness
import Mathlib.Topology.Instances.Rat
import Definitions.hex_8e.hex_07.Def_Eden_RationalFrequency
import Theorems.hex_27.hex_99.Thm_Eden_torus_subset_frequencyPeriodicSet
import Theorems.hex_e4.hex_f6.Thm_Eden_frequencyAsymptoticDimension_bound_and_eq
import Theorems.hex_24.hex_e3.Thm_Eden_torus_nonempty
import Theorems.hex_f2.hex_04.Thm_Eden_torus_subset_attractor


set_option autoImplicit true
noncomputable section
open Set
open Eden
namespace Eden
theorem _root_.solution {c : ℝ} (hc : 4 < c) (ν : ℚ) :
    IsGreatest (frequencyAsymptoticDimension c ν '' frequencyPeriodicSet c ν)
      (targetDimension c) := by
  constructor
  · obtain ⟨p, hp⟩ := torus_nonempty
    exact ⟨p, torus_subset_frequencyPeriodicSet c ν hp,
      (frequencyAsymptoticDimension_bound_and_eq hc ν (torus_subset_attractor hp)).2.mpr hp⟩
  · rintro d ⟨p, hp, rfl⟩
    exact (frequencyAsymptoticDimension_bound_and_eq hc ν hp.1).1
end Eden
