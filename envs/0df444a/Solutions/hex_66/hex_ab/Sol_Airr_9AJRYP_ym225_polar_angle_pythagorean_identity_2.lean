-- Prove2me | solution 2 for Airr_9AJRYP.ym225_polar_angle_pythagorean_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T04:20:02.891758+00:00
-- url     : https://prove2.me/submissions/a1eadaed-cdd9-435b-bb72-b563df9e5a7a

import Theorems.hex_a1.hex_76.Thm_Airr_9AJRYP_add_assoc_z
import Theorems.hex_a3.hex_0f.Thm_Airr_9AJRYP_add_comm_z
import Theorems.hex_6a.hex_3e.Thm_Airr_9AJRYP_add_mul_z
import Theorems.hex_64.hex_74.Thm_Airr_9AJRYP_add_sub_cancel_z
import Theorems.hex_52.hex_6e.Thm_Airr_9AJRYP_mul_add_z
import Theorems.hex_1f.hex_56.Thm_Airr_9AJRYP_mul_comm_z

open Airr_9AJRYP

theorem solution (a b c d : Nat)
    (hsum : b + d = c) (hpyth : a * a + b * b = c * c) :
    d * (c + b) = a * a := by
  have h1 : c * c = (b + d) * (b + d) := by rw [hsum]
  have h2 : (b + d) * (b + d) = b * b + d * (c + b) := by
    calc
      (b + d) * (b + d) = b * (b + d) + d * (b + d) := add_mul_z b d (b + d)
      _ = (b * b + b * d) + d * (b + d) := congrArg (· + d * (b + d)) (mul_add_z b b d)
      _ = b * b + (b * d + d * (b + d)) := add_assoc_z (b * b) (b * d) (d * (b + d))
      _ = b * b + (d * b + d * (b + d)) := congrArg (fun x => b * b + (x + d * (b + d))) (mul_comm_z b d)
      _ = b * b + (d * (b + d) + d * b) := congrArg (b * b + ·) (add_comm_z (d * b) (d * (b + d)))
      _ = b * b + d * ((b + d) + b) := congrArg (b * b + ·) (mul_add_z d (b + d) b).symm
      _ = b * b + d * (c + b) := by rw [hsum]
  have h3 : a * a + b * b = d * (c + b) + b * b := by
    calc
      a * a + b * b = c * c := hpyth
      _ = (b + d) * (b + d) := h1
      _ = b * b + d * (c + b) := h2
      _ = d * (c + b) + b * b := add_comm_z (b * b) (d * (c + b))
  have h4 : (a * a + b * b) - b * b = (d * (c + b) + b * b) - b * b := congrArg (· - b * b) h3
  rw [add_sub_cancel_z (a * a) (b * b), add_sub_cancel_z (d * (c + b)) (b * b)] at h4
  exact h4.symm
