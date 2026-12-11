-- Prove2me | solution 1 for Airr_8F3AVS.NonlinearChoiWeyl.int_sq_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:39:02.178411+00:00
-- url     : https://prove2.me/submissions/eb00b969-7032-41c0-a92c-30dcd3627e23

import Definitions.hex_59.hex_51.Def_NonlinearChoiWeyl_8F3AVS

open Airr_8F3AVS.NonlinearChoiWeyl Airr_8F3AVS.NonlinearChoiWeyl.GInt Airr_8F3AVS.NonlinearChoiWeyl.Q4 Airr_8F3AVS.NonlinearChoiWeyl.ZPhi Airr_8F3AVS.NonlinearChoiWeyl.EInt Airr_8F3AVS NonlinearChoiWeyl GInt ZPhi EInt

theorem solution (a : Int) : a * a ≥ 0 := by
  rcases Int.le_total 0 a with h | h
  · exact Int.mul_nonneg h h
  · have h' : -a ≥ 0 := by omega
    have heq : a * a = (-a) * (-a) := by grind
    rw [heq]
    exact Int.mul_nonneg h' h'
