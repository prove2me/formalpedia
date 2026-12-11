-- Prove2me | solution 1 for DynApproxIdx.Main.native_standard_arenas_separated
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T11:20:04.510042+00:00
-- url     : https://prove2.me/submissions/3503742d-5190-46e7-9060-93bb39cec76f

import Definitions.hex_b2.hex_fa.Def_DynApproxIdx_Main_NativeStandardArenasSeparated

open DynApproxIdx.Main DynApproxIdx.Main.NativeStandardArenasSeparated
open DynApproxIdx.Main.NativeParseLevels (arenaAt)

theorem solution : NativeStandardArenasSeparated.Spec := by
  intro ops R B jobs U H hJ l _ l' _
  unfold arenaAt
  cases h1 : NativeParseInfo.kind (ops l) <;> cases h2 : NativeParseInfo.kind (ops l') <;>
    simp [NativeParseLevelsInit.arenas,MeasuredSpliceCompanion.base] <;> omega
