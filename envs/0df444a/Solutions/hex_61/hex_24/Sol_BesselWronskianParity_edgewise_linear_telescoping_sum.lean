-- Prove2me | solution 1 for BesselWronskianParity.edgewise_linear_telescoping_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T16:59:35.232028+00:00
-- url     : https://prove2.me/submissions/d7781982-4017-400a-9b4e-11976b64512e

import Definitions.hex_8e.hex_85.Def_BesselWronskianParity_9X38F6
import Theorems.hex_bb.hex_f2.Thm_BesselWronskianParity_altSign_succ

open BesselWronskianParity

theorem solution (w : Nat → Int) (N : Nat) :
    sumOneTo
      (fun m => altSign m * (m : Int) *
        (w m * (((m - 1 : Nat) : Int) * w (m - 1) + ((m + 1 : Nat) : Int) * w (m + 1))))
      N
    = altSign N * (N : Int) * ((N + 1 : Nat) : Int) * w N * w (N + 1) := by
  induction N with
  | zero =>
    simp [sumOneTo]
  | succ k ih =>
    simp only [sumOneTo, ih]
    rw [altSign_succ]
    have hsub : k + 1 - 1 = k := by omega
    rw [hsub]
    grind
