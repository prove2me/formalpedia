-- Prove2me | solution 1 for QuantumInertia.thm3_polynomial_ivt_inertia_signs
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T21:34:03.106348+00:00
-- url     : https://prove2.me/submissions/1cf2201f-f3fb-42ae-957a-6452f7e2c2eb

import Definitions.hex_0f.hex_ec.Def_QuantumInertiaCore_9XBB64

open QuantumInertia QuantumInertia.ZG

theorem solution :
    (evalQ (-3) > 0 ∧ evalQ 0 < 0 ∧ evalQ 1 > 0) ∧
    (evalP (-3) = 73 ∧ evalP (-3) > 0 ∧ evalP 0 < 0 ∧ evalP 1 > 0 ∧ evalP 2 < 0 ∧ evalP 3 = 13 ∧ evalP 3 > 0) ∧
    (evalR (-3) < 0 ∧ evalR 0 > 0 ∧ evalR 1 < 0 ∧ evalR 3 > 0) := by
  decide
