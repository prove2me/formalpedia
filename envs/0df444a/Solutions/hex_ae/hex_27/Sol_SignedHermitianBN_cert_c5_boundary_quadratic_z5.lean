-- Prove2me | solution 1 for SignedHermitianBN.cert_c5_boundary_quadratic_z5
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T13:35:12.970955+00:00
-- url     : https://prove2.me/submissions/bb4439ef-d01a-4568-8b19-e4d5c19f7662

import Definitions.hex_f0.hex_85.Def_SignedHermitianBollobasNikiforovCore_81JB98

open SignedHermitianBN SignedHermitianBN.Z5

theorem solution :
    let A : Z5 := ⟨-2, 1⟩
    let two_t0 : Z5 := ⟨3, -1⟩
    let s5m1 : Z5 := ⟨-1, 1⟩
    let c0 : Z5 := ⟨16, -7⟩
    (A * A - Z5.scale 2 (s5m1 * A) + c0 = ⟨11, -5⟩) ∧
    (two_t0 * two_t0 - Z5.scale 4 (s5m1 * two_t0) + Z5.scale 4 c0 = ⟨110, -50⟩) ∧
    ((11 : Int) * 11 < 5 * 5 * 5) := by
  decide
