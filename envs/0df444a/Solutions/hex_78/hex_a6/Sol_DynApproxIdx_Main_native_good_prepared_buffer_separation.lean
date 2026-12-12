-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_prepared_buffer_separation
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-12T13:37:58.944201+00:00
-- url     : https://prove2.me/submissions/7beafc42-be72-4c10-a43c-ed3d5b213654

import Definitions.hex_e2.hex_1e.Def_DynApproxIdx_Main_NativeGoodPreparedBufferSeparation

theorem solution : DynApproxIdx.Main.NativeGoodPreparedBufferSeparation.Spec := by
  intro parseU fallbackU h
  have hmul : 69 * parseU + 69 ≤ 69 * fallbackU := by
    have := Nat.mul_le_mul_left 69 h
    nlinarith
  simp [DynApproxIdx.Main.NativeEnterRejectedMode.middle,
    DynApproxIdx.Main.DualPatchFringes.scratch]
  omega
