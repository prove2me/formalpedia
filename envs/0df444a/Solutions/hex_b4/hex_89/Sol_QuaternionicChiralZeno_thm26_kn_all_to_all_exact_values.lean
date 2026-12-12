-- Prove2me | solution 1 for QuaternionicChiralZeno.thm26_kn_all_to_all_exact_values
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:59:05.231406+00:00
-- url     : https://prove2.me/submissions/21d23ab9-0e01-48df-9c57-280c24ee043f

import Definitions.hex_3e.hex_ac.Def_QuaternionicChiralZenoCurvature_8ET8R2

open QuaternionicChiralZeno QuaternionicChiralZeno.Quat

theorem solution :
    -- Cleared-denominator checks: (N+2)^2 - N^4 = 2*N*(N+2) * (num/den)
    let f (N : Int) : Int := (N + 2) * (N + 2) - N * N * N * N
    (f 2 = 0) ∧
    (f 3 * 15 = 2 * 3 * 5 * (-28)) ∧
    (f 4 * 12 = 2 * 4 * 6 * (-55)) ∧
    (f 5 * 35 = 2 * 5 * 7 * (-288)) ∧
    (f 6 * 6  = 2 * 6 * 8 * (-77)) := by
  decide
