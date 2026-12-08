-- Prove2me | solution 1 for VpVnpSeparationCore.perm3_ne_det3_over_Z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T07:36:20.407027+00:00
-- url     : https://prove2.me/submissions/b1aea5ae-1cbb-4308-9f9e-1f1571d27819

import Definitions.hex_1b.hex_11.Def_VpVnpSeparationCore_91RAWQ

open VpVnpSeparationCore

theorem solution :
    let J3 : Mat3 := ⟨1, 1, 1, 1, 1, 1, 1, 1, 1⟩
    perm3 J3 = 6 ∧ det3 J3 = 0 ∧ perm3 J3 ≠ det3 J3 := by
  refine ⟨rfl, rfl, by decide⟩
