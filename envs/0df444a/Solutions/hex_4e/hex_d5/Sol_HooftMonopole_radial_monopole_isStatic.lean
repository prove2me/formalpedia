-- Prove2me | solution 1 for HooftMonopole.radial_monopole_isStatic
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @steinfurt
-- created : 2026-12-11T20:05:13.85713+00:00
-- url     : https://prove2.me/submissions/39d9cc1c-9efe-45da-a09a-9fedda182df8
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_7c.hex_b8.Def_HooftMonopole_Defs
import Definitions.hex_00.hex_6d.Def_HooftMonopole_Radial
import Theorems.hex_2f.hex_06.Thm_HooftMonopole_radial_energy_integrable
import Theorems.hex_82.hex_8c.Thm_HooftMonopole_radial_stationary

open MeasureTheory Filter Topology Real

theorem solution (e lam F : ℝ) (q w : ℝ → ℝ)
    (h : HooftMonopole.IsRadialMonopole e lam F q w) :
    HooftMonopole.IsStaticSolution e lam F (HooftMonopole.hedgehogHiggs q)
      (HooftMonopole.hedgehogGauge w) :=
  ⟨h.1, h.2.1, HooftMonopole.radial_energy_integrable e lam F q w h,
   HooftMonopole.radial_stationary e lam F q w h⟩
