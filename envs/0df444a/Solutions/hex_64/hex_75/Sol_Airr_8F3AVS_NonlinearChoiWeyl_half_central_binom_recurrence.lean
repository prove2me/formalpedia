-- Prove2me | solution 1 for Airr_8F3AVS.NonlinearChoiWeyl.half_central_binom_recurrence
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:36:20.405938+00:00
-- url     : https://prove2.me/submissions/97fbe21d-0eab-4c02-988e-6b2c3c3e7250

import Definitions.hex_59.hex_51.Def_NonlinearChoiWeyl_8F3AVS
import Theorems.hex_56.hex_c1.Thm_Airr_8F3AVS_NonlinearChoiWeyl_binom_succ_succ
import Theorems.hex_6b.hex_48.Thm_Airr_8F3AVS_NonlinearChoiWeyl_binom_symm
import Theorems.hex_78.hex_e7.Thm_Airr_8F3AVS_NonlinearChoiWeyl_succ_mul_binom_succ

open Airr_8F3AVS.NonlinearChoiWeyl Airr_8F3AVS.NonlinearChoiWeyl.GInt Airr_8F3AVS.NonlinearChoiWeyl.Q4 Airr_8F3AVS.NonlinearChoiWeyl.ZPhi Airr_8F3AVS.NonlinearChoiWeyl.EInt Airr_8F3AVS NonlinearChoiWeyl GInt ZPhi EInt

theorem solution (n : Nat) (hn : n ≥ 1) :
    (n + 1) * binom (2 * n + 1) (n + 1) = 2 * (2 * n + 1) * binom (2 * n - 1) n := by
  have h1 : (n + 1) * binom (2 * n + 1) (n + 1) = (2 * n + 1) * binom (2 * n) n :=
    succ_mul_binom_succ (2 * n) n
  have h2 : binom (2 * n) n = 2 * binom (2 * n - 1) n := by
    have h2n : 2 * n = (2 * n - 1) + 1 := by omega
    have hnn : n = (n - 1) + 1 := by omega
    have hstep : binom (2 * n) n = binom (2 * n - 1) (n - 1) + binom (2 * n - 1) n := by
      have hp := binom_succ_succ (2 * n - 1) (n - 1)
      rw [← h2n, ← hnn] at hp
      exact hp
    have hsym : binom (2 * n - 1) (n - 1) = binom (2 * n - 1) n := by
      have h := binom_symm (2 * n - 1) (n - 1) (by omega)
      have heq : 2 * n - 1 - (n - 1) = n := by omega
      rw [heq] at h
      exact h
    rw [hstep, hsym]
    omega
  rw [h1, h2]
  grind
