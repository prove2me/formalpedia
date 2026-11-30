-- Prove2me | solution 2 for Scott1980.Neighborhood.Exercise115.not_isomorphic
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:22:06.005159+00:00
-- url     : https://prove2.me/submissions/71ba1e99-7e20-4f85-a550-1ae666fbc2ec

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Tactic
import Definitions.hex_f4.hex_2c.Def_Scott1980_Neighborhood_Exercise115
import Theorems.hex_13.hex_f4.Thm_Scott1980_Neighborhood_Exercise115_flat_no_three_chain
import Theorems.hex_32.hex_8d.Thm_Scott1980_Neighborhood_Exercise115_stem_three_chain
import Theorems.hex_7c.hex_d8.Thm_Scott1980_Neighborhood_Isomorphic_symm


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise115
open Scott1980.Neighborhood NeighborhoodSystem
namespace Scott1980.Neighborhood.Exercise115
theorem _root_.solution : ¬ (flat ≅ᴰ stem) := by
  rintro ⟨e⟩
  obtain ⟨a, b, c, hab, hbc⟩ := stem_three_chain
  exact flat_no_three_chain
    ⟨e.symm a, e.symm b, e.symm c, e.symm.lt_iff_lt.mpr hab, e.symm.lt_iff_lt.mpr hbc⟩
end Scott1980.Neighborhood.Exercise115
