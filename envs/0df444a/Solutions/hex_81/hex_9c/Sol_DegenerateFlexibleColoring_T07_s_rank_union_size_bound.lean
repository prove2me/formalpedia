-- Prove2me | solution 1 for DegenerateFlexibleColoring.T07_s_rank_union_size_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:47:48.229514+00:00
-- url     : https://prove2.me/submissions/1f274934-5c8c-4190-b73d-340f3c3b8247

import Definitions.hex_27.hex_d0.Def_DegenerateFlexibleColoringCert_90NT7R

open DegenerateFlexibleColoring

theorem solution (d s : Nat) :
    1 + d * ((d + 1 + s) - 1) = 1 + d * (d + s) := by
  have : (d + 1 + s) - 1 = d + s := by omega
  rw [this]
