-- Prove2me | solution 1 for QuantumKineticProofreading.T04_uniform_equilibrium_commutes
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T08:36:30.629802+00:00
-- url     : https://prove2.me/submissions/b3705256-99ce-4793-b1e6-1f7d38893fe4

import Definitions.hex_0e.hex_4a.Def_QuantumKineticProofreading_9X98SA

open QuantumKineticProofreading

theorem solution (c f_s p0 H_ij : Int) :
    H_ij * (c * f_s * p0) - (c * f_s * p0) * H_ij = 0 := by
  rw [Int.mul_comm H_ij (c * f_s * p0)]
  omega
