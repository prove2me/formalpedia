-- Prove2me | solution 1 for DynApproxIdx.Main.native_emit_packed_errata_tail_group
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T20:36:45.6027+00:00
-- url     : https://prove2.me/submissions/2bad2602-58b0-4666-bd58-6dfd93077655

import Definitions.hex_e2.hex_8d.Def_DynApproxIdx_Main_NativeErrataTailGroup
import Theorems.hex_bf.hex_77.Thm_DynApproxIdx_Main_native_scan_packed_errata_group
import Theorems.hex_ea.hex_b6.Thm_DynApproxIdx_Main_native_filter_exhausted_errata_tail_rows

open DynApproxIdx.Main DynApproxIdx.Main.NativeErrataTailGroup DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.NativeErrataTailFilter (recipe)
open DynApproxIdx.Main.NativeErrataDivergenceEntries (rowAt vectorAt)

theorem solution : NativeErrataTailGroup.Spec := by
  constructor
  · intro back R ordered parent rows links vectors stride table ref db I s ready
    let plan:=recipe back
    have decoder : NativeErrataPackedGroup.Input back R ordered parent rows links vectors stride table ref plan db I s := by
      refine ⟨ready.layout,ready.valid,ready.stable,ready.size,?_,?_⟩
      · intro x _
        dsimp [plan,recipe]
        split <;> decide
      · intro u inv i w x onRow bound ci cw
        obtain ⟨id,direct,child⟩:=ready.decode u inv i w x onRow bound ci cw
        exact ⟨id,direct,fun v config=>native_filter_exhausted_errata_tail_rows.1 back R table
          (rowAt rows w) (links+w) (vectorAt vectors stride w) stride ref x v (child v config)⟩
    obtain ⟨cost,d,cb,run,count,refs,records,stable,ip,ot,preserve⟩:=
      native_scan_packed_errata_group.1 back R ordered parent rows links vectors stride table ref plan db I s decoder
    exact ⟨cost,d,cb,run,count,refs,records,native_filter_exhausted_errata_tail_rows.2.1 back ref db ready.endpoints,
      stable,ip,ot,preserve⟩
  · intro back
    exact native_scan_packed_errata_group.2 (recipe back) (native_filter_exhausted_errata_tail_rows.2.2 back)
