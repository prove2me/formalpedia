-- Prove2me | solution 1 for Airr_8F3AVS.NonlinearChoiWeyl.binom_sym_n2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:36:53.534816+00:00
-- url     : https://prove2.me/submissions/4b7cc770-edb0-45fd-8839-f6965c29e8f3

import Definitions.hex_59.hex_51.Def_NonlinearChoiWeyl_8F3AVS
import Theorems.hex_56.hex_c1.Thm_Airr_8F3AVS_NonlinearChoiWeyl_binom_succ_succ
import Theorems.hex_6b.hex_48.Thm_Airr_8F3AVS_NonlinearChoiWeyl_binom_symm
import Theorems.hex_fe.hex_e9.Thm_Airr_8F3AVS_NonlinearChoiWeyl_binom_zero_right

open Airr_8F3AVS.NonlinearChoiWeyl Airr_8F3AVS.NonlinearChoiWeyl.GInt Airr_8F3AVS.NonlinearChoiWeyl.Q4 Airr_8F3AVS.NonlinearChoiWeyl.ZPhi Airr_8F3AVS.NonlinearChoiWeyl.EInt Airr_8F3AVS NonlinearChoiWeyl GInt ZPhi EInt

theorem solution (r : Nat) : binom (r + 1) r = r + 1 := by
  have h1 : ∀ m, binom m 1 = m := by
    intro m
    induction m with
    | zero => rfl
    | succ m' ih =>
      rw [binom_succ_succ, binom_zero_right, ih]
      omega
  have hsym := binom_symm (r + 1) r (by omega)
  have hsub : r + 1 - r = 1 := by omega
  rw [hsym, hsub, h1]
