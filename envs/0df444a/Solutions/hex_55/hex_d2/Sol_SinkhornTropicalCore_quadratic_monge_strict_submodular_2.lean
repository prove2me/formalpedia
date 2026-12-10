-- Prove2me | solution 2 for SinkhornTropicalCore.quadratic_monge_strict_submodular
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T19:11:11.619272+00:00
-- url     : https://prove2.me/submissions/01edf903-4adc-49b7-9a28-3d45570a8345

import Definitions.hex_35.hex_ce.Def_SinkhornTropicalCore_91CR4Z
import Theorems.hex_c9.hex_69.Thm_SinkhornTropicalCore_quadratic_monge_cross_ratio_exact

open SinkhornTropicalCore

theorem solution (i i' j j' : Int) (hi : i < i') (hj : j < j') :
    0 < quadCost i j' + quadCost i' j - quadCost i j - quadCost i' j' := by
  rw [quadratic_monge_cross_ratio_exact]
  have h1 : 0 < i' - i := by omega
  have h2 : 0 < j' - j := by omega
  have h3 : 0 < 2 * (i' - i) := by omega
  exact Int.mul_pos h3 h2
