-- Prove2me | solution 1 for NDLSpread.diameter2_master_spread_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T14:15:42.756788+00:00
-- url     : https://prove2.me/submissions/c74b04aa-97d4-4927-8e6e-e01d9f280072

import Definitions.hex_93.hex_38.Def_NDLSpreadAndKyFanCore_931ARP
import Theorems.hex_5a.hex_f6.Thm_NDLSpread_spread_centering_parallelogram_identity

open NDLSpread

theorem solution (d2 dn M Bulk E2m1 R Sdef Dir : Int)
    (hSpec : E2m1 = (d2 - M) * (d2 - M) + (dn - M) * (dn - M) + Bulk)
    (hKant : 8 * E2m1 = M * M + 16 * R - 16 * Sdef - 12 * Dir) :
    4 * ((dn - d2) * (dn - d2)) =
      M * M + 16 * R
      - 4 * ((dn + d2 - 2 * M) * (dn + d2 - 2 * M))
      - 8 * Bulk - 16 * Sdef - 12 * Dir := by
  have hp := spread_centering_parallelogram_identity d2 dn M
  rw [hSpec] at hKant
  omega
