-- Prove2me | solution 1 for YM227.block_dirichlet_charpoly_identities
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T00:25:43.374793+00:00
-- url     : https://prove2.me/submissions/587c9a78-ca89-42f9-b132-2bac16124815

import Definitions.hex_9f.hex_d9.Def_Core_851T1K
import Theorems.hex_6c.hex_d9.Thm_YM227_add_assoc_z
import Theorems.hex_fd.hex_9c.Thm_YM227_add_comm_z
import Theorems.hex_6f.hex_1d.Thm_YM227_mul_assoc_z

open YM227

theorem solution (u lam : Nat) :
    (u * u) * (u * u) + 64 = (u * u * u * u) + 64 ∧
    (lam * lam + 64) + 12 = (lam * lam + 12) + 64 ∧
    (2 ^ 3 * 4 ^ 5 * 6 ^ 3 * 24 : Nat) = 2 ^ 19 * 3 ^ 4 ∧
    (12 ^ 12 * 16 ^ 2 : Nat) = 2 ^ 32 * 3 ^ 12 := by
  refine ⟨?_, ?_, rfl, rfl⟩
  · exact congrArg (· + 64) (mul_assoc_z (u * u) u u).symm
  · exact Eq.trans (add_assoc_z (lam * lam) 64 12)
      (Eq.trans (congrArg (lam * lam + ·) (add_comm_z 64 12)) (add_assoc_z (lam * lam) 12 64).symm)
