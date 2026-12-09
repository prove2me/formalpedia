-- Prove2me | solution 1 for CartesianChebyshevSNFCore.cycle_collapse_dim
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T12:35:20.388453+00:00
-- url     : https://prove2.me/submissions/27190cbd-970f-49b9-8e9a-34469ccadd2f

import Definitions.hex_0f.hex_2b.Def_CartesianChebyshevSNFCore_8TQA96

open CartesianChebyshevSNFCore

theorem solution (m n : Nat) (hm : 2 <= m) : (m - 2) * n + 2 * n = m * n := by
  have h1 : m = (m - 2) + 2 := by omega
  conv => rhs; rw [h1]
  rw [Nat.add_mul]
