-- Prove2me | solution 1 for SimplicialBrouwer.amgm_surplus_absorption_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T12:42:23.324636+00:00
-- url     : https://prove2.me/submissions/8662eec7-3db4-46c0-ad88-113ec456e352

import Definitions.hex_15.hex_22.Def_SimplicialBrouwerCore_8BWBY5
import Theorems.hex_65.hex_8e.Thm_SimplicialBrouwer_amgm_surplus_absorption_identity
import Theorems.hex_cf.hex_0b.Thm_SimplicialBrouwer_sq_nonneg_int

open SimplicialBrouwer

theorem solution (r y s : Int) :
    2 * (r - 1) * s * y ≤ (r - 1) * (r - 1) * (y * y) + s * s := by
  have hid := amgm_surplus_absorption_identity r y s
  have hnn := sq_nonneg_int ((r - 1) * y - s)
  omega
