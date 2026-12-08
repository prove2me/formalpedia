-- Prove2me | solution 1 for YM195.thm2_symanzik_tree_normalization_family
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T15:34:35.270749+00:00
-- url     : https://prove2.me/submissions/84b4938a-32fa-4fe6-9c86-eba2ab3757bb

import Theorems.hex_97.hex_d9.Thm_YM195_add_assoc_z
import Theorems.hex_70.hex_00.Thm_YM195_add_comm_z
import Theorems.hex_0c.hex_2d.Thm_YM195_add_mul_z
import Theorems.hex_ce.hex_e1.Thm_YM195_mul_add_z
import Theorems.hex_8c.hex_16.Thm_YM195_mul_assoc_z

open YM195

theorem solution (p r : Nat) :
    (4 * (2 * (p + r) + p) = 4 * (p + r) + 4 * r + 8 * p) ∧
    (6 * (4 * 2) = 6 * 4 + 24 * 1) := by
  refine ⟨?_, rfl⟩
  have h44 : 4 * p + 4 * p = 8 * p := (add_mul_z 4 4 p).symm
  calc
    4 * (2 * (p + r) + p) = 4 * (2 * (p + r)) + 4 * p := mul_add_z 4 (2 * (p + r)) p
    _ = (4 * 2) * (p + r) + 4 * p := congrArg (· + 4 * p) (mul_assoc_z 4 2 (p + r)).symm
    _ = (4 + 4) * (p + r) + 4 * p := rfl
    _ = (4 * (p + r) + 4 * (p + r)) + 4 * p := congrArg (· + 4 * p) (add_mul_z 4 4 (p + r))
    _ = 4 * (p + r) + (4 * (p + r) + 4 * p) := add_assoc_z (4 * (p + r)) (4 * (p + r)) (4 * p)
    _ = 4 * (p + r) + ((4 * p + 4 * r) + 4 * p) := congrArg (fun x => 4 * (p + r) + (x + 4 * p)) (mul_add_z 4 p r)
    _ = 4 * (p + r) + ((4 * r + 4 * p) + 4 * p) := congrArg (fun x => 4 * (p + r) + (x + 4 * p)) (add_comm_z (4 * p) (4 * r))
    _ = 4 * (p + r) + (4 * r + (4 * p + 4 * p)) := congrArg (4 * (p + r) + ·) (add_assoc_z (4 * r) (4 * p) (4 * p))
    _ = 4 * (p + r) + (4 * r + 8 * p) := congrArg (fun x => 4 * (p + r) + (4 * r + x)) h44
    _ = 4 * (p + r) + 4 * r + 8 * p := (add_assoc_z (4 * (p + r)) (4 * r) (8 * p)).symm
