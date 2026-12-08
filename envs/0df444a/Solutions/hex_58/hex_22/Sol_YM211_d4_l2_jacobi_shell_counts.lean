-- Prove2me | solution 1 for YM211.d4_l2_jacobi_shell_counts
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T06:27:10.468952+00:00
-- url     : https://prove2.me/submissions/f8dbbbd2-837d-4c2b-b37f-432a24298b51

import Definitions.hex_13.hex_3d.Def_Core_95B96Y

open YM211

theorem solution :
    24 * 1 = 24 ∧
    24 * 1 = 24 ∧
    24 * (1 + 3) = 96 ∧
    24 * 1 = 24 ∧
    24 * (1 + 5) = 144 ∧
    24 * (1 + 3) = 96 ∧
    24 * (1 + 7) = 192 ∧
    24 * 1 = 24 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
