-- Prove2me | solution 1 for DynApproxIdx.Main.native_parse_levels_no_letter_stable
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-12T06:09:11.347894+00:00
-- url     : https://prove2.me/submissions/fe4f6c38-4335-4a20-915b-174b77ce725c

import Definitions.hex_7f.hex_03.Def_DynApproxIdx_Main_NativeParseLevelsNoLetterStable
import Theorems.hex_be.hex_14.Thm_DynApproxIdx_Main_native_parse_levels_schedule_stable

open DynApproxIdx.Main
open DynApproxIdx.Main.NativeParseLevelsNoLetterStable
open DynApproxIdx.Main.NativeParseLevelsNoLetter
open DynApproxIdx.Main.NativeParseLevelsScheduleStable
open DynApproxIdx.Main.NativeRunEditDirectory
open DynApproxIdx.Main.FixedScaleController

theorem solution : NativeParseLevelsNoLetterStable.Spec := by
  intro w ops arenas D H top U rows xs dones decs names s d image high stable
  rcases image with ⟨sound, nonletter⟩
  rcases sound with ⟨base, family⟩
  have preserved := native_parse_levels_schedule_stable w ops arenas D H top U rows xs dones decs names s d base high stable
  exact ⟨⟨preserved, family⟩, nonletter⟩
