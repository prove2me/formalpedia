-- Prove2me | solution 1 for HeilmannLiebCommutators.thm44_d6_cubic_upper_closure
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T20:08:10.784771+00:00
-- url     : https://prove2.me/submissions/8e744c6f-2d40-4aa8-ac43-96c1a9a11fe8

import Definitions.hex_15.hex_74.Def_HeilmannLiebCommutators_991A0V
import Theorems.hex_07.hex_fe.Thm_HeilmannLiebCommutators_mpoly_eq_sound

open HeilmannLiebCommutators

theorem solution (t : Int) :
    64 * (1 + 2 * t) - 9 * (1 + t)^2 * (7 - 3 * t^2) =
      (3 * t - 1)^2 * (3 * t^2 + 8 * t + 1) := by
  have hnorm : normE e44L = normE e44R := by rfl
  have h := mpoly_eq_sound e44L e44R hnorm (fun _ => t)
  simp only [e44L, e44R, evalE] at h
  exact h
