-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_prepared_row_items
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-14T02:43:59.463381+00:00
-- url     : https://prove2.me/submissions/72e15b33-ed8c-4ff9-b0b4-e026cbc09f10

import Definitions.hex_fa.hex_40.Def_DynApproxIdx_Main_NativeGoodPreparedRowItems

open DynApproxIdx.Main
open NativeGoodPreparedRowItems NativeSubstringPassInput NativeReplacementTree

theorem solution : NativeGoodPreparedRowItems.Spec := by
  intro radix widthBase sideBase leftBase rightBase dst rs r hr
  refine ⟨(r.2, 1), ?_, rfl⟩
  simp [fromRows, Plan.items, blocks, units]
  exact ⟨r.1, by simpa using hr⟩
