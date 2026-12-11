-- Prove2me | solution 1 for MetricGraphVertexZetaSharp.hypergeom_arg_perfect_square
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:23:06.239544+00:00
-- url     : https://prove2.me/submissions/b503fb9e-c63b-48ce-a7c3-2f2458ba6d6d

import Definitions.hex_bb.hex_0e.Def_MetricGraphVertexZetaSharp_8PK95F

open MetricGraphVertexZetaSharp

theorem solution (d : Nat) (hd : d >= 2) :
    d * d = 4 * (d - 1) + (d - 2) * (d - 2) := by
  have h1 : d = (d - 2) + 2 := by omega
  have h2 : d - 1 = (d - 2) + 1 := by omega
  rw [h2]
  generalize d - 2 = u at h1 ⊢
  rw [h1]
  have hexp : (u + 2) * (u + 2) = u * u + 4 * u + 4 := by
    calc (u + 2) * (u + 2) = (u + 2) * u + (u + 2) * 2 := Nat.mul_add (u + 2) u 2
    _ = u * u + 2 * u + (u * 2 + 4) := by rw [Nat.add_mul, Nat.add_mul]
    _ = u * u + 4 * u + 4 := by omega
  omega
