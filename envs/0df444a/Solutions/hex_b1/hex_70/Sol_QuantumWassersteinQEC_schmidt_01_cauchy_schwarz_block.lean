-- Prove2me | solution 1 for QuantumWassersteinQEC.schmidt_01_cauchy_schwarz_block
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:52:07.527483+00:00
-- url     : https://prove2.me/submissions/2bae042f-b118-4e38-8e95-2a209daeb7d3

import Definitions.hex_3b.hex_d6.Def_QuantumWassersteinQEC_8Q888V

open QuantumWassersteinQEC QuantumWassersteinQEC.QuadInt

theorem solution (p0 p1 r2 : Int)
    (hp0 : 0 < p0) (hp1 : 0 < p1)
    (hr : 4 * r2 = (p0 + p1) * (p0 + p1) + 4 * p0 * p1) :
    0 < (p0 + p1) * (p0 + p1) ∧
    (p0 + p1) * (p0 + p1) < 4 * r2 := by
  have hsum : 0 < p0 + p1 := by omega
  have hsq : 0 < (p0 + p1) * (p0 + p1) := Int.mul_pos hsum hsum
  have hprod : 0 < p0 * p1 := Int.mul_pos hp0 hp1
  have h4 : 0 < 4 * p0 * p1 := by
    rw [Int.mul_assoc]
    exact Int.mul_pos (by decide) hprod
  omega
