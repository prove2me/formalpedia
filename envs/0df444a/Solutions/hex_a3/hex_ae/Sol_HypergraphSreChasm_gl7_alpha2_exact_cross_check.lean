-- Prove2me | solution 1 for HypergraphSreChasm.gl7_alpha2_exact_cross_check
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T17:52:14.435652+00:00
-- url     : https://prove2.me/submissions/993c6729-b9a5-4401-b647-e99b67bf2f98

import Definitions.hex_6b.hex_cd.Def_HypergraphSreChasm_8HBTXD

open HypergraphSreChasm

theorem solution :
    (1 * 16384 + 11811 * 5632 + 2314956 * 2944 + 45354240 * 1936
      + 59527440 * 1600 + 21165312 * 1264 + 1763776 * 2272 + 2222357760 * 1264
      + 17778862080 * 928 + 238109760 * 928 + 444471552 * 592
      + 13545799680 * 760 : Nat) * 262144 = 2 ^ 35 * 16384 * 14113 := by
  decide
