-- Prove2me | solution 1 for DynApproxIdx.Main.native_parse_levels_schedule_stable
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T13:24:00.561419+00:00
-- url     : https://prove2.me/submissions/0c7b59b6-e725-4701-bb44-2f8d7c6f6aba

import Definitions.hex_7f.hex_95.Def_DynApproxIdx_Main_NativeParseLevelsScheduleStable
import Theorems.hex_b7.hex_fa.Thm_DynApproxIdx_Main_native_parse_levels_frame

open DynApproxIdx.Main DynApproxIdx.Main.NativeParseLevelsScheduleStable
open DynApproxIdx.Main.NativeParseLevels (Image arenaAt)
open DynApproxIdx.Main.NativeRunEditDirectory (Stable)
open DynApproxIdx.Main.DirectoryParseRepair (minSource)
open DynApproxIdx.Main.MeasuredSpliceCompanion (base)

 theorem solution : NativeParseLevelsScheduleStable.Spec := by
  intro w ops arenas D H top U rows xs dones decs names s d image high stable
  rcases stable with ⟨mem,_,_,_⟩
  apply native_parse_levels_frame ops arenas D H top U rows xs dones decs names (SignatureArena.observe s) (SignatureArena.observe d) image high
  · intro c hD htop
    have h := mem c (le_trans (by omega) (le_trans image.directory hD))
    simpa [SignatureArena.observe] using congrArg BitVec.toNat h
  · intro l hl q hq k hk
    have levels := image.levels l hl
    rcases levels.1 with ⟨_, lim128, limC, _⟩
    have enough : 128 ≤ (arenaAt ops arenas l).C := le_trans lim128 limC
    have cellBound : 128 ≤ base (arenaAt ops arenas l).C q+k := by
      unfold base
      omega
    have h := mem (base (arenaAt ops arenas l).C q+k) cellBound
    simpa [SignatureArena.observe] using congrArg BitVec.toNat h
