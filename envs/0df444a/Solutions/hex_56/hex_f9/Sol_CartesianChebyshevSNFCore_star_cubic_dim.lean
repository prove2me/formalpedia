-- Prove2me | solution 1 for CartesianChebyshevSNFCore.star_cubic_dim
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T12:35:31.791605+00:00
-- url     : https://prove2.me/submissions/cc6a41a0-a657-4042-b36b-4749c90948b9

import Definitions.hex_0f.hex_2b.Def_CartesianChebyshevSNFCore_8TQA96

open CartesianChebyshevSNFCore

theorem solution (m n : Nat) (hm : 3 <= m) : 2 * n + (m - 3) * n + n = m * n := by
  have h1 : m = (m - 3) + 3 := by omega
  conv => rhs; rw [h1]
  rw [Nat.add_mul]
  omega
