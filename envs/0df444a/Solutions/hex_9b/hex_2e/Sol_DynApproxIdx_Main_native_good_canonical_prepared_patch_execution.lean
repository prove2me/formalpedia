-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_canonical_prepared_patch_execution
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-12T14:41:06.770469+00:00
-- url     : https://prove2.me/submissions/7008a910-1af9-4746-a892-1ab4edd99bb1

import Definitions.hex_1e.hex_14.Def_DynApproxIdx_Main_NativeGoodCanonicalPreparedPatchExecution
import Theorems.hex_e3.hex_70.Thm_DynApproxIdx_Main_native_good_canonical_prepared_patch_input
import Theorems.hex_c4.hex_62.Thm_DynApproxIdx_Main_native_fixed_scale_dual_fringe_buffers

open DynApproxIdx.Main
open DynApproxIdx.Main.NativeGoodCanonicalPreparedPatchExecution
open DynApproxIdx.Main.NativeGoodCanonicalPreparedPatchInput
open DynApproxIdx.Main.NativeGoodCanonicalEditStartPrepared
open DynApproxIdx.Main.NativeGoodDistinctPointerInstall
open DynApproxIdx.Main.NativePatchRelay
open DynApproxIdx.Main.NativeNumericFormation
open DynApproxIdx.Main.DualPatchFringes
open DynApproxIdx.Main.NativeMeasuredSplice
open DynApproxIdx.Main.NativeRunBoundaries
open DynApproxIdx.Main.RangeTree.RAM

theorem solution : NativeGoodCanonicalPreparedPatchExecution.Spec := by
  intro R ops ts L parseNames e i bo bn u d d' L' window hpointers hOldPtr hNewPtr
  intro op a D j H top U row x done dec name before after hR hbefore hafter layout
  subst R
  have input := native_good_canonical_prepared_patch_input ops ts L parseNames e i bo bn u d' L'
    window op a D j H top U row x done dec name before after hbefore hafter layout
  have run := native_fixed_scale_dual_fringe_buffers op a D j H top U row x done dec name i bo bn
    before after (NativePatchRelay.spelling L') (fun _ => false)
  obtain ⟨room, eval, compiled⟩ := run
  rcases eval d' input with ⟨k, d'', hk, heval, houtput⟩
  exact ⟨k, d'', hk, heval, houtput⟩
