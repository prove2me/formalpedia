-- Prove2me | solution 1 for LieLindbladMilnorSpinParity.milnor_berger_regime_split
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:08:43.158142+00:00
-- url     : https://prove2.me/submissions/d3043479-acb1-4393-a5ca-03d6b5904c85

import Definitions.hex_95.hex_03.Def_LieLindbladMilnorSpinParity_83BB30

open LieLindbladMilnorSpinParity

theorem solution (two_lam : Int) (hpos : 0 < two_lam) :
    (0 < two_lam - 1 ↔ 1 < two_lam) ∧
    (two_lam - 1 = 1 ↔ two_lam = 2) ∧
    (1 < two_lam - 1 ↔ 2 < two_lam) := by
  omega
