-- Prove2me | solution 1 for HeilmannLiebCommutators.thm45_d6_cubic_lower_closure
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T20:08:27.393957+00:00
-- url     : https://prove2.me/submissions/1097494d-f7ce-4caf-a70a-da93c66ecf96

import Definitions.hex_15.hex_74.Def_HeilmannLiebCommutators_991A0V
import Theorems.hex_07.hex_fe.Thm_HeilmannLiebCommutators_mpoly_eq_sound

open HeilmannLiebCommutators

theorem solution (t : Int) :
    4 * (4 * (1 - t^2) - 3) - 3 * (1 + t)^2 * (1 - 2 * t) =
      (1 - t) * (1 - 2 * t) * (3 * t + 1) := by
  have hnorm : normE e45L = normE e45R := by rfl
  have h := mpoly_eq_sound e45L e45R hnorm (fun _ => t)
  simp only [e45L, e45R, evalE] at h
  exact h
