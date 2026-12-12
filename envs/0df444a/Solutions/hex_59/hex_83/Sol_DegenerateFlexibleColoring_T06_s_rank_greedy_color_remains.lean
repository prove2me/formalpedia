-- Prove2me | solution 1 for DegenerateFlexibleColoring.T06_s_rank_greedy_color_remains
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:47:31.668381+00:00
-- url     : https://prove2.me/submissions/ce08dc01-0c4b-4ddb-9960-916ec58de01d

import Definitions.hex_27.hex_d0.Def_DegenerateFlexibleColoringCert_90NT7R

open DegenerateFlexibleColoring

theorem solution (d s back_forb fwd_forb : Nat)
    (hb : back_forb ≤ d) (hf : fwd_forb ≤ s) :
    1 ≤ (d + 1 + s) - back_forb - fwd_forb := by
  omega
