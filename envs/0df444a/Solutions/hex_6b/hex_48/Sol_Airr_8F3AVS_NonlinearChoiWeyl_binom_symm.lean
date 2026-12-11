-- Prove2me | solution 1 for Airr_8F3AVS.NonlinearChoiWeyl.binom_symm
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:35:46.889901+00:00
-- url     : https://prove2.me/submissions/bc67757f-892d-42e3-857d-8716639523bd

import Definitions.hex_59.hex_51.Def_NonlinearChoiWeyl_8F3AVS
import Theorems.hex_4d.hex_2e.Thm_Airr_8F3AVS_NonlinearChoiWeyl_binom_self
import Theorems.hex_56.hex_c1.Thm_Airr_8F3AVS_NonlinearChoiWeyl_binom_succ_succ
import Theorems.hex_fe.hex_e9.Thm_Airr_8F3AVS_NonlinearChoiWeyl_binom_zero_right

open Airr_8F3AVS.NonlinearChoiWeyl Airr_8F3AVS.NonlinearChoiWeyl.GInt Airr_8F3AVS.NonlinearChoiWeyl.Q4 Airr_8F3AVS.NonlinearChoiWeyl.ZPhi Airr_8F3AVS.NonlinearChoiWeyl.EInt Airr_8F3AVS NonlinearChoiWeyl GInt ZPhi EInt

theorem solution (n k : Nat) (hk : k ≤ n) : binom n k = binom n (n - k) := by
  induction n generalizing k with
  | zero =>
    have : k = 0 := by omega
    subst this; rfl
  | succ n ih =>
    cases k with
    | zero =>
      simp only [Nat.sub_zero, binom_zero_right, binom_self]
    | succ k' =>
      by_cases hkn : k' = n
      · subst hkn
        simp only [Nat.sub_self, binom_zero_right, binom_self]
      · have hk1 : k' ≤ n := by omega
        have hk2 : k' + 1 ≤ n := by omega
        have hsub : n + 1 - (k' + 1) = (n - (k' + 1)) + 1 := by omega
        have hsub2 : n - k' = (n - (k' + 1)) + 1 := by omega
        rw [binom_succ_succ, ih k' hk1, ih (k' + 1) hk2]
        rw [hsub, binom_succ_succ, hsub2, Nat.add_comm]
