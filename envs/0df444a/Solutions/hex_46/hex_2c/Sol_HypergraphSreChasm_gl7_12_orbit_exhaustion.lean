-- Prove2me | solution 1 for HypergraphSreChasm.gl7_12_orbit_exhaustion
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T17:51:57.795647+00:00
-- url     : https://prove2.me/submissions/07509bf2-3e06-4ec8-b8e9-734a98de4fad

import Definitions.hex_6b.hex_cd.Def_HypergraphSreChasm_8HBTXD

open HypergraphSreChasm

theorem solution :
    let gl7 : Nat := 127 * 126 * 124 * 120 * 112 * 96 * 64
    gl7 = 163849992929280 ∧
    (1 + 11811 + 2314956 + 45354240 + 59527440 + 21165312
      + 1763776 + 2222357760 + 17778862080 + 238109760
      + 444471552 + 13545799680 : Nat) = 2 ^ 35 ∧
    gl7 / 13545799680 = 12096 ∧
    gl7 / 444471552 = 368640 ∧
    gl7 / 238109760 = 688128 ∧
    gl7 % 1 = 0 ∧ gl7 % 11811 = 0 ∧ gl7 % 2314956 = 0 ∧
    gl7 % 45354240 = 0 ∧ gl7 % 59527440 = 0 ∧ gl7 % 21165312 = 0 ∧
    gl7 % 1763776 = 0 ∧ gl7 % 2222357760 = 0 ∧ gl7 % 17778862080 = 0 ∧
    gl7 % 238109760 = 0 ∧ gl7 % 444471552 = 0 ∧ gl7 % 13545799680 = 0 := by
  decide
