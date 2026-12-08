-- Prove2me | solution 1 for F128ChebyshevPrismCoronaCore.corona_empty_A_dim
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T22:21:37.651039+00:00
-- url     : https://prove2.me/submissions/29726f05-2128-4e5a-b8d1-9bb996d72f7c

import Definitions.hex_b9.hex_f2.Def_ChebyshevPrismCoronaSNFCore_911900

open F128ChebyshevPrismCoronaCore

theorem solution (n m : Nat) (hm : 1 <= m) :
    2 * n + n * (m - 1) = n * (m + 1) := by
  have h1 : 2 + (m - 1) = m + 1 := by omega
  calc
    2 * n + n * (m - 1) = n * 2 + n * (m - 1) := by rw [Nat.mul_comm 2 n]
    _ = n * (2 + (m - 1)) := (Nat.mul_add n 2 (m - 1)).symm
    _ = n * (m + 1) := by rw [h1]
