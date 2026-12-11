-- Prove2me | solution 1 for ReinhartNDL.aspect_ratio_branch_neg_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T00:38:34.397782+00:00
-- url     : https://prove2.me/submissions/3d5372ac-2a82-4248-b306-b550437c1fe8

import Definitions.hex_34.hex_95.Def_ReinhartNormalizedDistanceLaplacianCore_8JDTRK
import Theorems.hex_7f.hex_fa.Thm_ReinhartNDL_sq_add

open ReinhartNDL

theorem solution (D x z : Int) :
    D * ((D + 1) * ((x + z) * (x + z)) - 2 * (x * x + z * z)) - 4 * D * x * z
      = D * (D - 1) * ((x + z) * (x + z)) := by
  have h4 : 4 * D * x * z = D * (4 * (x * z)) := by
    rw [Int.mul_assoc (4 * D) x z, Int.mul_assoc 4 D (x * z),
        ← Int.mul_assoc 4 D (x * z), Int.mul_comm 4 D, Int.mul_assoc D 4 (x * z)]
  have hL : D * ((D + 1) * ((x + z) * (x + z)) - 2 * (x * x + z * z)) - 4 * D * x * z
      = D * (((D + 1) * ((x + z) * (x + z)) - 2 * (x * x + z * z)) - 4 * (x * z)) := by
    rw [h4, ← Int.mul_sub D]
  have hR : D * (D - 1) * ((x + z) * (x + z)) = D * ((D - 1) * ((x + z) * (x + z))) :=
    Int.mul_assoc D (D - 1) ((x + z) * (x + z))
  rw [hL, hR]
  apply congrArg (D * ·)
  rw [sq_add x z]
  rw [Int.add_mul D 1, Int.sub_mul D 1, Int.one_mul]
  omega
