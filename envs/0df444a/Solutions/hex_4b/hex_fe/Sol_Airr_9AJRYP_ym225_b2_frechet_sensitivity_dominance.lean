-- Prove2me | solution 1 for Airr_9AJRYP.ym225_b2_frechet_sensitivity_dominance
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T04:20:53.101567+00:00
-- url     : https://prove2.me/submissions/2b153494-3624-447f-b59c-3cd80fd0ca76

import Theorems.hex_a1.hex_76.Thm_Airr_9AJRYP_add_assoc_z
import Theorems.hex_a3.hex_0f.Thm_Airr_9AJRYP_add_comm_z
import Theorems.hex_6a.hex_3e.Thm_Airr_9AJRYP_add_mul_z
import Theorems.hex_64.hex_74.Thm_Airr_9AJRYP_add_sub_cancel_z
import Theorems.hex_6b.hex_38.Thm_Airr_9AJRYP_lt_add_succ_z
import Theorems.hex_52.hex_6e.Thm_Airr_9AJRYP_mul_add_z
import Theorems.hex_34.hex_09.Thm_Airr_9AJRYP_one_mul_z

open Airr_9AJRYP

theorem solution (p d : Nat) :
    let q := p + d + 1
    (3 * q - p < 4 * q - 2 * p) ∧
    (207 * 625 < 100 * 1296) := by
  dsimp only
  refine ⟨?_, Nat.le_of_ble_eq_true rfl⟩
  have hl : 3 * (p + d + 1) - p = 2 * p + 3 * d + 3 := by
    have h1 : 3 * (p + d + 1) = (2 * p + 3 * d + 3) + p := by
      calc
        3 * (p + d + 1) = 3 * (p + d) + 3 * 1 := mul_add_z 3 (p + d) 1
        _ = (3 * p + 3 * d) + 3 := congrArg (· + 3) (mul_add_z 3 p d)
        _ = ((2 * p + p) + 3 * d) + 3 := by
          have h3p : 3 * p = 2 * p + p := by
            calc
              3 * p = 2 * p + 1 * p := add_mul_z 2 1 p
              _ = 2 * p + p := congrArg (2 * p + ·) (one_mul_z p)
          rw [h3p]
        _ = (2 * p + (p + 3 * d)) + 3 := congrArg (· + 3) (add_assoc_z (2 * p) p (3 * d))
        _ = (2 * p + (3 * d + p)) + 3 := congrArg (fun x => (2 * p + x) + 3) (add_comm_z p (3 * d))
        _ = ((2 * p + 3 * d) + p) + 3 := congrArg (· + 3) (add_assoc_z (2 * p) (3 * d) p).symm
        _ = (2 * p + 3 * d) + (p + 3) := add_assoc_z (2 * p + 3 * d) p 3
        _ = (2 * p + 3 * d) + (3 + p) := congrArg ((2 * p + 3 * d) + ·) (add_comm_z p 3)
        _ = ((2 * p + 3 * d) + 3) + p := (add_assoc_z (2 * p + 3 * d) 3 p).symm
    rw [h1, add_sub_cancel_z]
  have hr : 4 * (p + d + 1) - 2 * p = (2 * p + 3 * d + 3) + (d + 1) := by
    have h2 : 4 * (p + d + 1) = ((2 * p + 3 * d + 3) + (d + 1)) + 2 * p := by
      calc
        4 * (p + d + 1) = 4 * (p + d) + 4 := mul_add_z 4 (p + d) 1
        _ = (4 * p + 4 * d) + 4 := congrArg (· + 4) (mul_add_z 4 p d)
        _ = ((2 * p + 2 * p) + (3 * d + d)) + (3 + 1) := by
          have hp : 4 * p = 2 * p + 2 * p := add_mul_z 2 2 p
          have hd : 4 * d = 3 * d + d := by
            calc
              4 * d = 3 * d + 1 * d := add_mul_z 3 1 d
              _ = 3 * d + d := congrArg (3 * d + ·) (one_mul_z d)
          rw [hp, hd]
        _ = ((2 * p + 3 * d) + (2 * p + d)) + (3 + 1) := by
          have hswap : (2 * p + 2 * p) + (3 * d + d) = (2 * p + 3 * d) + (2 * p + d) := by
            calc
              (2 * p + 2 * p) + (3 * d + d)
                  = 2 * p + (2 * p + (3 * d + d)) := add_assoc_z (2 * p) (2 * p) (3 * d + d)
              _ = 2 * p + ((2 * p + 3 * d) + d) := congrArg (2 * p + ·) (add_assoc_z (2 * p) (3 * d) d).symm
              _ = 2 * p + ((3 * d + 2 * p) + d) := congrArg (fun x => 2 * p + (x + d)) (add_comm_z (2 * p) (3 * d))
              _ = 2 * p + (3 * d + (2 * p + d)) := congrArg (2 * p + ·) (add_assoc_z (3 * d) (2 * p) d)
              _ = (2 * p + 3 * d) + (2 * p + d) := (add_assoc_z (2 * p) (3 * d) (2 * p + d)).symm
          rw [hswap]
        _ = (2 * p + 3 * d) + ((2 * p + d) + (3 + 1)) := add_assoc_z (2 * p + 3 * d) (2 * p + d) (3 + 1)
        _ = (2 * p + 3 * d) + (3 + (2 * p + (d + 1))) := by
          have hmid : (2 * p + d) + (3 + 1) = 3 + (2 * p + (d + 1)) := by
            calc
              (2 * p + d) + (3 + 1) = ((2 * p + d) + 3) + 1 := (add_assoc_z (2 * p + d) 3 1).symm
              _ = (3 + (2 * p + d)) + 1 := congrArg (· + 1) (add_comm_z (2 * p + d) 3)
              _ = 3 + ((2 * p + d) + 1) := add_assoc_z 3 (2 * p + d) 1
              _ = 3 + (2 * p + (d + 1)) := congrArg (3 + ·) (add_assoc_z (2 * p) d 1)
          rw [hmid]
        _ = ((2 * p + 3 * d) + 3) + (2 * p + (d + 1)) := (add_assoc_z (2 * p + 3 * d) 3 (2 * p + (d + 1))).symm
        _ = ((2 * p + 3 * d) + 3) + ((d + 1) + 2 * p) := congrArg (((2 * p + 3 * d) + 3) + ·) (add_comm_z (2 * p) (d + 1))
        _ = (((2 * p + 3 * d) + 3) + (d + 1)) + 2 * p := (add_assoc_z ((2 * p + 3 * d) + 3) (d + 1) (2 * p)).symm
    rw [h2, add_sub_cancel_z]
  rw [hl, hr]
  exact lt_add_succ_z (2 * p + 3 * d + 3) d
