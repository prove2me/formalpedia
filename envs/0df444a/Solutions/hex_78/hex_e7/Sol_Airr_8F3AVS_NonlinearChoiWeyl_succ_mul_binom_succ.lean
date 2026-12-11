-- Prove2me | solution 1 for Airr_8F3AVS.NonlinearChoiWeyl.succ_mul_binom_succ
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:36:03.605208+00:00
-- url     : https://prove2.me/submissions/1e660c4d-a271-465c-b9f2-ccd08fd5818f

import Definitions.hex_59.hex_51.Def_NonlinearChoiWeyl_8F3AVS
import Theorems.hex_56.hex_c1.Thm_Airr_8F3AVS_NonlinearChoiWeyl_binom_succ_succ
import Theorems.hex_fe.hex_e9.Thm_Airr_8F3AVS_NonlinearChoiWeyl_binom_zero_right

open Airr_8F3AVS.NonlinearChoiWeyl Airr_8F3AVS.NonlinearChoiWeyl.GInt Airr_8F3AVS.NonlinearChoiWeyl.Q4 Airr_8F3AVS.NonlinearChoiWeyl.ZPhi Airr_8F3AVS.NonlinearChoiWeyl.EInt Airr_8F3AVS NonlinearChoiWeyl GInt ZPhi EInt

theorem solution (n k : Nat) :
    (k + 1) * binom (n + 1) (k + 1) = (n + 1) * binom n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ k' =>
      simp only [binom]
      omega
  | succ n ih =>
    cases k with
    | zero =>
      have h1 : ∀ m, binom m 1 = m := by
        intro m
        induction m with
        | zero => rfl
        | succ m' ihm =>
          rw [binom_succ_succ, binom_zero_right, ihm]
          omega
      rw [binom_zero_right, h1 (n + 2)]
      omega
    | succ k' =>
      rw [binom_succ_succ, Nat.mul_add]
      have hA := ih k'
      have hB := ih (k' + 1)
      have hsplit : (k' + 2) * binom (n + 1) (k' + 1) =
          (k' + 1) * binom (n + 1) (k' + 1) + binom (n + 1) (k' + 1) := by
        grind
      rw [hsplit, hA, hB]
      have hR : (n + 2) * binom (n + 1) (k' + 1) =
          (n + 1) * binom (n + 1) (k' + 1) + binom (n + 1) (k' + 1) := by
        grind
      rw [hR, binom_succ_succ, Nat.mul_add]
      omega
