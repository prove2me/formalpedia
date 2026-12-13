-- Prove2me | solution 1 for DynApproxIdx.Main.native_origin_ready_after_old_of_ready_after_old
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T05:26:26.503763+00:00
-- url     : https://prove2.me/submissions/76952ce6-c9f5-4a7b-babd-f7857e6caeda

import Definitions.hex_8a.hex_32.Def_DynApproxIdx_Main_NativeOriginReadyAfterOldOfReadyAfterOld

open DynApproxIdx.Main NativeOriginReadyAfterOldOfReadyAfterOld
open NativeExecutePatchPair NativeExecutePatchPairOrigin

theorem solution : NativeOriginReadyAfterOldOfReadyAfterOld.Spec := by
  intro bits σ B top root e x y w side t L before hReady
  intro words start root' L' g d hPublished hFrame
  intro _publishedTable hProvenance
  exact hReady words start root' L' g d hPublished hFrame
