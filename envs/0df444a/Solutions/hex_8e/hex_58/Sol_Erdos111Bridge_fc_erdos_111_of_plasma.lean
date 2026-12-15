-- Prove2me | solution 1 for Erdos111Bridge.fc_erdos_111_of_plasma
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:03:56.099011+00:00
-- url     : https://prove2.me/submissions/5c638392-5000-4f9c-a4d3-d8f6bd32e57b

import Mathlib
import Definitions.hex_f8.hex_44.Def_E111_Bridge
import Theorems.hex_68.hex_b7.Thm_Plasma_chromaticCardinal_eq
import Theorems.hex_92.hex_a8.Thm_Erdos111Bridge_h_le_hG

universe u 

open Filter Cardinal SimpleGraph Set
open scoped Cardinal
open Erdos111Bridge
open Plasma FC
variable {V : Type*} {G : SimpleGraph V}
theorem solution (hP : Plasma.Erdos111Statement) : FC.Erdos111Statement := by
  intro V G hG1
  have hP' := hP V G (by rw [Plasma.chromaticCardinal_eq]; exact hG1)
  refine tendsto_atTop_mono' atTop ?_ hP'
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact div_le_div_of_nonneg_right (by exact_mod_cast h_le_hG G n hn) (Nat.cast_nonneg n)
