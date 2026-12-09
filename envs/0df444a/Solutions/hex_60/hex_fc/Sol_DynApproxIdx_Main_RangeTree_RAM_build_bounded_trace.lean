-- Prove2me | solution 1 for DynApproxIdx.Main.RangeTree.RAM.build_bounded_trace
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T15:49:16.77782+00:00
-- url     : https://prove2.me/submissions/898eaaa2-28eb-4f8f-b534-cf8b31eab19d
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_8a.hex_77.Def_DynApproxIdx_Main_RangeTreeProgram
import Theorems.hex_9f.hex_4f.Thm_DynApproxIdx_Main_RangeTree_RAM_read_point_arrays
import Theorems.hex_87.hex_13.Thm_DynApproxIdx_Main_RangeTree_RAM_sort_identifiers_by_x
import Theorems.hex_e5.hex_d4.Thm_DynApproxIdx_Main_RangeTree_RAM_build_secondary_levels

namespace DynApproxIdx.Main.RangeTree.RAM

/-- Only the surviving sort buffer, the input coordinates and n cross this phase boundary. -/
theorem build_trace_of_phases (hs : SortXTrace) (hl : LevelTrace) : BuildTrace := by
  obtain ⟨S,hs⟩ := hs
  obtain ⟨L,hl⟩ := hl
  refine ⟨8+S+L,?_⟩
  intro pts σ hw
  obtain ⟨i,u,hi,bi,ui⟩ := read_point_arrays pts σ hw
  obtain ⟨j,v,hj,bj,vj⟩ := hs pts σ hw u ui
  obtain ⟨k,t,hk,bk,empty,layout⟩ := hl pts σ hw v vj
  refine ⟨i+(j+(k+0)),t,.seq hi (.seq hj (.seq hk (.skip _))),?_,empty,layout⟩
  have hh : 1 ≤ H pts.length := by simp [H]
  have bi' : i ≤ 8*(pts.length+1)*H pts.length := by
    calc i ≤ 8*(pts.length+1) := by omega
         _ ≤ _ := Nat.le_mul_of_pos_right _ hh
  simp only [Nat.add_mul]
  omega

end DynApproxIdx.Main.RangeTree.RAM

open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.RangeTree DynApproxIdx.Main.RangeTree.RAM

theorem solution : BuildTrace := by
  exact build_trace_of_phases sort_identifiers_by_x build_secondary_levels
