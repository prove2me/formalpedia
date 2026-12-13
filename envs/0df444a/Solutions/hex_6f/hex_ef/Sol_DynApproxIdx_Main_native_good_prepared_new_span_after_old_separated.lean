-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_prepared_new_span_after_old_separated
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T01:39:36.844633+00:00
-- url     : https://prove2.me/submissions/3e746cb9-94b3-4544-8b7e-86fe046c8a54

import Definitions.hex_75.hex_39.Def_DynApproxIdx_Main_NativeGoodPreparedNewSpanAfterOldSeparated
import Theorems.hex_46.hex_9c.Thm_DynApproxIdx_Main_native_good_prepared_new_source_floor_shifted
import Theorems.hex_7c.hex_9d.Thm_DynApproxIdx_Main_native_prepared_new_window_separated_span

open DynApproxIdx.Main NativeGoodPreparedNewSpanAfterOldSeparated
open NativeGoodPreparedNewSourceFloorShifted NativePreparedNewWindowSeparatedSpan
open NativeExecutePatchPair NativePatchWindowLoad DualPatchFringes NativeNumericFormation
open NativeRunBoundaries SignatureArena RangeTree.RAM DynBrooks

theorem solution : NativeGoodPreparedNewSpanAfterOldSeparated.Spec := by
  intro bits σ B top words start parseU fallbackU e x y w side before after
    hframe hspan hseparation hysrc hscale hparse hlower halloc hmid htop hstart
  have hfloor := native_good_prepared_new_source_floor_shifted parseU fallbackU top words
    y.middle e.lower hscale hparse hlower halloc hmid
  have hsep : x.limit ≤ y.middle - 3*e.lower.toList.length ∨
      y.middle + 3*y.ids.length + 3*e.upper.toList.length ≤ start := by
    simpa [hysrc] using hseparation
  exact native_prepared_new_window_separated_span top words start x.limit y.middle w side
    e.lower e.upper y.ids before after hframe hspan htop hstart hfloor.2.2
    hfloor.2.1 hsep
