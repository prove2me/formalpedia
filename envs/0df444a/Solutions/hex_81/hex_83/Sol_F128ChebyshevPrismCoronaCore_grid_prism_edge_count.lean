-- Prove2me | solution 1 for F128ChebyshevPrismCoronaCore.grid_prism_edge_count
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T22:25:33.337185+00:00
-- url     : https://prove2.me/submissions/bece0e53-6c3d-47e9-8d4d-ed25aa8a3c26

import Definitions.hex_b9.hex_f2.Def_ChebyshevPrismCoronaSNFCore_911900

open F128ChebyshevPrismCoronaCore

theorem solution (eG n r : Nat) :
    r * eG + n * (r - 1) = eG * r + n * (r - 1) := by rw [Nat.mul_comm r eG]
