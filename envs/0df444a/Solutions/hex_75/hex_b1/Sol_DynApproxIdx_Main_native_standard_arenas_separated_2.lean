-- Prove2me | solution 2 for DynApproxIdx.Main.native_standard_arenas_separated
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T11:27:56.989516+00:00
-- url     : https://prove2.me/submissions/f063984d-4b89-42f5-8709-43890e24b42f

import Definitions.hex_b2.hex_fa.Def_DynApproxIdx_Main_NativeStandardArenasSeparated

open DynApproxIdx.Main DynApproxIdx.Main.NativeStandardArenasSeparated

theorem solution : NativeStandardArenasSeparated.Spec := by
  intro ops R B jobs U H h l hl l' hl'
  unfold DynApproxIdx.Main.NativeParseLevels.arenaAt
  generalize DynApproxIdx.Main.NativeParseInfo.kind (ops l) = a
  generalize DynApproxIdx.Main.NativeParseInfo.kind (ops l') = b
  cases a <;> cases b <;>
    simp_all [DynApproxIdx.Main.NativeParseLevelsInit.arenas, DynApproxIdx.Main.MeasuredSpliceCompanion.base] <;> omega
