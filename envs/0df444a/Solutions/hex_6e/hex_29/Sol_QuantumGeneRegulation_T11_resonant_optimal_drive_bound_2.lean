-- Prove2me | solution 2 for QuantumGeneRegulation.T11_resonant_optimal_drive_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T13:05:12.203711+00:00
-- url     : https://prove2.me/submissions/5855fd5c-8b4a-46a6-8ff0-8a1995b75e6d

import Theorems.hex_c8.hex_13.Thm_QuantumGeneRegulation_T05_classical_finite_g_bound

open QuantumGeneRegulation

theorem solution (y u : Int) :
    y * ((1 + u) * (1 + u)) ≤ (y + 1) * (y + u * u) :=
  T05_classical_finite_g_bound y u
