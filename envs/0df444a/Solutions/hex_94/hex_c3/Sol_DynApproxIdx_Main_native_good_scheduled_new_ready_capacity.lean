-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_scheduled_new_ready_capacity
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T02:10:53.864701+00:00
-- url     : https://prove2.me/submissions/1e065890-c9fd-4bd3-8a00-9259671e0346

import Definitions.hex_0a.hex_0b.Def_DynApproxIdx_Main_NativeGoodScheduledNewReadyCapacity
import Theorems.hex_0f.hex_6a.Thm_DynApproxIdx_Main_native_good_scheduled_plan_new_window_geometry
import Theorems.hex_06.hex_a3.Thm_DynApproxIdx_Main_native_scheduled_new_capacity_from_sizes

set_option maxHeartbeats 5000000

open DynApproxIdx.Main
open NativeGoodScheduledNewReadyCapacity NativeGoodScheduledPlanNewWindowGeometry
open NativeScheduledNewCapacityFromSizes NativeExecuteEditLayer NativeExecutePatchPair
open NativePatchWindowLoad NativeRunBoundaries NativeNumericBatch OrderedNameTable
open NumericParsePass
open FixedScaleController NativeGoodFallbackPatchBankWindow NativeEnterRejectedMode
open DualPatchFringes SignatureArena

theorem solution : NativeGoodScheduledNewReadyCapacity.Spec := by
  intro bits b s power σ B top root H rawOld rawNew fallbackU e x y w side t L c words start root' L' g d lower
    hs hbase hcount hraw hH hpower hscale htop hlower hold hpub hNext hOldText hNewSize hedge hlarge
  have hcapacities := native_scheduled_new_capacity_from_sizes b s power σ B top root H rawOld rawNew
    e x y w side t L c words start root' L' g d fallbackU lower
    hs hbase hraw hH hpower hscale htop hlower hold hpub hNext hOldText hNewSize hedge
  intro j hj p he hy hU hphase hbank hmiddle hrows hframe hspan
  have hlowerP : p.edges.lower.toList.length ≤ 1 := by rw [← he]; exact (hedge j hj).1
  have hupperP : p.edges.upper.toList.length ≤ 1 := by rw [← he]; exact (hedge j hj).2
  have hgeometry := native_good_scheduled_plan_new_window_geometry b s power H rawNew σ B top
    (words j) (start j) fallbackU j p (w j) (side j) (c j) (d j)
    hs hcount (by omega) hH hj hU hphase hbank hmiddle hrows hframe hspan hscale
    hlowerP hupperP (htop j hj) (hlarge j hj).1 (hlarge j hj).2
  have hcapacity := hcapacities j hj
  have hcapacity' : top+words j+
      wordCharge (count (pack (t j) ((x j).rows (e j) (side j))).2+(y j).size (e j))*(y j).size (e j) <
        middle fallbackU-3*p.edges.lower.toList.length := by
    simpa [he, hy, hlower j hj] using hcapacity
  have hsource : p.right.source = middle fallbackU - 3*p.edges.lower.toList.length := by
    simp [NativeExecuteEditLayer.Plan.right, NativeEmitParentPatch.window, hmiddle]
  refine ⟨?_, ?_, hgeometry.2.2⟩
  · exact hgeometry.1
  · rw [hsource]
    exact hcapacity'

