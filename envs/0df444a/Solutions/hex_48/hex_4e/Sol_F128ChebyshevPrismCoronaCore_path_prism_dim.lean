-- Prove2me | solution 1 for F128ChebyshevPrismCoronaCore.path_prism_dim
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T22:21:04.185352+00:00
-- url     : https://prove2.me/submissions/3acdbd19-e554-4312-a4fa-6bd546d99496

import Definitions.hex_b9.hex_f2.Def_ChebyshevPrismCoronaSNFCore_911900

open F128ChebyshevPrismCoronaCore

theorem solution (n r : Nat) (hr : 1 <= r) :
    n * (r - 1) + n = n * r := by
  have h1 : r - 1 + 1 = r := Nat.sub_add_cancel hr
  calc
    n * (r - 1) + n = n * (r - 1) + n * 1 := by simp [Nat.mul_one]
    _ = n * (r - 1 + 1) := (Nat.mul_add n (r - 1) 1).symm
    _ = n * r := by rw [h1]
