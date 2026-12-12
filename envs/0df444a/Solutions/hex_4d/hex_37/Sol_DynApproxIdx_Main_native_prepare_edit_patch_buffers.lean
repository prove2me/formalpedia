-- Prove2me | solution 1 for DynApproxIdx.Main.native_prepare_edit_patch_buffers
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-12T05:48:21.821816+00:00
-- url     : https://prove2.me/submissions/0de719a7-147e-4be8-9b87-c96eb23e54af

import Definitions.hex_e9.hex_7e.Def_DynApproxIdx_Main_NativePrepareEditPatchBuffers
import Theorems.hex_ba.hex_0f.Thm_DynApproxIdx_Main_native_prepare_edit_patch_buffers_except_origin

open DynApproxIdx.Main NativePrepareEditPatchBuffers

theorem solution : NativePrepareEditPatchBuffers.Spec := by
  intro op a D j H top U row x done dec name i bo bn before after w side s hin horigin
  exact native_prepare_edit_patch_buffers_except_origin op a D j H top U row x done dec name
    i bo bn before after w side s hin horigin
