-- Prove2me | solution 1 for CartesianChebyshevSNFCore.clique_quad_dim
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T12:35:43.211587+00:00
-- url     : https://prove2.me/submissions/9cb6cec9-1b51-4c07-a14d-1d70a7c2ccd8

import Definitions.hex_0f.hex_2b.Def_CartesianChebyshevSNFCore_8TQA96

open CartesianChebyshevSNFCore

theorem solution (m n : Nat) (hm : 2 <= m) : n + (m - 2) * n + n = m * n := by
  have h1 : m = (m - 2) + 2 := by omega
  conv => rhs; rw [h1]
  rw [Nat.add_mul]
  omega
