-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_prepared_new_source_floor_shifted
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-12T22:20:17.628955+00:00
-- url     : https://prove2.me/submissions/aac675e6-6eaa-4091-ac72-5b0903a3d29c

import Definitions.hex_d5.hex_bf.Def_DynApproxIdx_Main_NativeGoodPreparedNewSourceFloorShifted
import Theorems.hex_17.hex_ef.Thm_DynApproxIdx_Main_native_good_prepared_new_source_floor

open DynApproxIdx.Main NativeGoodPreparedNewSourceFloor NativeGoodPreparedNewSourceFloorShifted
open NativeEnterRejectedMode DualPatchFringes NativeRunBoundaries

theorem solution : NativeGoodPreparedNewSourceFloorShifted.Spec := by
  intro parseU fallbackU top words middle lower hscale hparse hlower htop hmiddle
  have hbase := native_good_prepared_new_source_floor parseU fallbackU top words lower
    hscale hparse hlower htop
  have hmono : sourceBase fallbackU lower ≤ middle - 3 * lower.toList.length := by
    dsimp [sourceBase]
    exact Nat.sub_le_sub_right hmiddle (3 * lower.toList.length)
  exact ⟨le_trans hbase.1 hmono, le_trans hbase.2.1 hmono, lt_of_lt_of_le hbase.2.2 hmono⟩
