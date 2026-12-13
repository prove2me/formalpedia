-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_prepared_context_edge_snapshot
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T13:04:11.68565+00:00
-- url     : https://prove2.me/submissions/08d10806-f0fa-4946-8402-9d890e29501b

import Definitions.hex_7c.hex_02.Def_DynApproxIdx_Main_NativeGoodPreparedContextEdgeSnapshot
import Theorems.hex_82.hex_6e.Thm_DynApproxIdx_Main_native_good_prepared_context_edge_vocabulary

open DynApproxIdx.Main.NativeGoodPreparedContextEdgeSnapshot

theorem solution : Spec := by
  intro H xs snapshots global j op decode name i id hhold hj hdecode hname hid
  have hlevel := hhold j hj
  obtain ⟨z, hlocal⟩ := DynApproxIdx.Main.native_good_prepared_context_edge_vocabulary
    op (xs j) decode name (snapshots j) (snapshots j) i hlevel.1 (by rfl) hdecode hname id hid
  obtain ⟨hbound, hvalue⟩ := List.getElem?_eq_some_iff.mp hlocal
  have hglobal := (List.prefix_iff_getElem?.mp hlevel.2) id hbound
  rw [hvalue] at hglobal
  exact ⟨z, hglobal⟩
