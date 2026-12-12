-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_empty_context_edges
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-12T15:05:10.617182+00:00
-- url     : https://prove2.me/submissions/ecb1f764-ad3d-4496-836b-120668d2232f

import Definitions.hex_31.hex_01.Def_DynApproxIdx_Main_NativeGoodEmptyContextEdges

open DynApproxIdx.Main
open DynApproxIdx.Main.NativeGoodEmptyContextEdges
open DynApproxIdx.Main.NativeEditFringes
open DynApproxIdx.Main.MeasuredParseEndpoints
open DynApproxIdx.Main.NativeRunBoundaries
open DynApproxIdx.Main.DualPatchFringes
open DynApproxIdx.Main.FixedScaleController
open DynApproxIdx.Main.OrderedNameTable
open RangeTree.RAM

theorem solution : NativeGoodEmptyContextEdges.Spec := by
  intro R wb sb bo bn mo mn dec name op s w side
  dsimp
  simp only [NativeEditFringes.sequence, DualPatchFringes.form, Option.map,
    Option.getD, List.take_nil, List.drop_nil]
  have hl : NativeEditFringes.left op name [] = none := by
    simp [NativeEditFringes.left, NativeEditFringes.wire,
      MeasuredParseEndpoints.descriptor, MeasuredParseEndpoints.info]
  have hr : NativeEditFringes.right op name [] = none := by
    simp [NativeEditFringes.right, NativeEditFringes.wire,
      MeasuredParseEndpoints.descriptor, MeasuredParseEndpoints.info]
  rw [hl, hr]
  simp [DualPatchFringes.edgeCells, NativeRunBoundaries.one]
