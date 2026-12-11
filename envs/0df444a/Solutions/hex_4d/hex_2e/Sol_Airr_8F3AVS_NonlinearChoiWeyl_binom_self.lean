-- Prove2me | solution 1 for Airr_8F3AVS.NonlinearChoiWeyl.binom_self
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:35:30.254632+00:00
-- url     : https://prove2.me/submissions/242e16c6-40ad-4e1b-9895-99ea3ab499fc

import Definitions.hex_59.hex_51.Def_NonlinearChoiWeyl_8F3AVS
import Theorems.hex_c5.hex_1a.Thm_Airr_8F3AVS_NonlinearChoiWeyl_binom_eq_zero_of_lt
import Theorems.hex_56.hex_c1.Thm_Airr_8F3AVS_NonlinearChoiWeyl_binom_succ_succ

open Airr_8F3AVS.NonlinearChoiWeyl Airr_8F3AVS.NonlinearChoiWeyl.GInt Airr_8F3AVS.NonlinearChoiWeyl.Q4 Airr_8F3AVS.NonlinearChoiWeyl.ZPhi Airr_8F3AVS.NonlinearChoiWeyl.EInt Airr_8F3AVS NonlinearChoiWeyl GInt ZPhi EInt

theorem solution (n : Nat) : binom n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [binom_succ_succ, ih, binom_eq_zero_of_lt (by omega)]
