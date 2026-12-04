-- Prove2me | solution 1 for TwoAssumptions.prop12_poisson_jacobian
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T17:08:55.861946+00:00
-- url     : https://prove2.me/submissions/8b4c0252-839a-49ee-8019-815bf9e87fc9

import Mathlib
import Definitions.hex_ac.hex_02.Def_RelPartMech_coordinates
open RelPartMech

theorem solution (f g : PhaseFn 1) (x p : Coord 1) :
    poisson f g x p =
      (Matrix.of ![![pdq 0 f x p, pdp 0 f x p], ![pdq 0 g x p, pdp 0 g x p]]).det := by
  simp [poisson, Matrix.det_fin_two]
