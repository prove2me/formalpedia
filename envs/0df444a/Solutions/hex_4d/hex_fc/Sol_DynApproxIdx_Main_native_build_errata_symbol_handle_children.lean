-- Prove2me | solution 1 for DynApproxIdx.Main.native_build_errata_symbol_handle_children
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T20:56:10.16467+00:00
-- url     : https://prove2.me/submissions/0442f3f9-3857-495a-8b6f-a82d3915f6dd

import Definitions.hex_4b.hex_bf.Def_DynApproxIdx_Main_NativeErrataSymbolHandlePass
import Theorems.hex_8e.hex_1e.Thm_DynApproxIdx_Main_native_start_errata_preorder_walk
import Theorems.hex_f1.hex_92.Thm_DynApproxIdx_Main_native_walk_errata_catalog_handles_with_routing_fields
import Theorems.hex_8b.hex_10.Thm_DynApproxIdx_Main_native_stage_errata_raw_handle
import Theorems.hex_cc.hex_bc.Thm_DynApproxIdx_Main_native_stage_errata_tail_handle

open DynApproxIdx.Main DynApproxIdx.Main.NativeErrataSymbolHandlePass DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.NativeErrataRoutedWalkStart (ordered)
open DynApproxIdx.Main.NativePackedSymbolRouting (buckets projection)
open DynApproxIdx.Main.NativeErrataCatalogWalkRouting (budget)
open DynApproxIdx.Main.NativeErrataDepthHandlePass (pivotWidth rewind)
open DynApproxIdx.Main.NativeErrataSubtreeRanks (width)
set_option maxHeartbeats 1500000

private theorem restart {R frame g n bank dest : ℕ} {u : NatState} {bs : List WeightedGroups.Item}
    (nonzero : 0 < R) (last : Finish frame g n bank dest bs u) :
    ∃ v,BEval R rewind u 1 v ∧ Start frame g n bank dest bs v ∧ v.input=u.input ∧ v.output=u.output ∧
      ∀j,j≠41 → v.mem j=u.mem j := by
  let v:=u.put 41 0
  have preserve (j : ℕ) (away : j≠41) : v.mem j=u.mem j := by simp [v,NatState.put,Function.update_of_ne away]
  obtain ⟨p63,p3,p40,p41,p42,p43,p44⟩:=last
  exact ⟨v,.set (by exact nonzero),⟨(preserve 63 (by decide)).trans p63,(preserve 3 (by decide)).trans p3,
    (preserve 40 (by decide)).trans p40,by simp [v,NatState.put],(preserve 42 (by decide)).trans p42,
    (preserve 43 (by decide)).trans p43,(preserve 44 (by decide)).trans p44⟩,rfl,rfl,preserve⟩

theorem solution : NativeErrataSymbolHandlePass.Spec := by
  constructor
  · intro back edit R frame g n bank dest stride rawStage lowerStage sameStage bs ids trace A I J K s ready
    obtain ⟨a,u,ab,prepare,start,table,ui,uo,heapU⟩:=native_start_errata_preorder_walk.1 R frame g n bank dest bs trace s
      ready.route
    have nonzero : 0 < R := by have := ready.route.limits.2.1;omega
    have atRoot := ready.initial u start table heapU
    have rawExecution : ∃ (cost : ℕ) (v : NatState),cost≤((ordered g n bs).map
        (budget (fun j=>rawCost (width bs j.1)) (fun j=>rawCost (pivotWidth j)))).sum+2 ∧
        BEval R (rawPass edit rawStage) u cost v ∧ Start frame g n bank dest bs v ∧ A v ∧ v.input=u.input ∧ v.output=u.output := by
      cases tag : edit with
      | false => exact ⟨0,u,Nat.zero_le _,.skip u,start,atRoot,rfl,rfl⟩
      | true =>
        obtain ⟨b,w,bb,walk,last,valid,wi,wo⟩:=native_walk_errata_catalog_handles_with_routing_fields.1 R frame
          (buckets g n) (projection g n) bank dest bs ids (ordered g n bs) (raw rawStage) (raw rawStage)
          (fun j=>rawCost (width bs j.1)) (fun j=>rawCost (pivotWidth j)) I u (ready.rawWalk tag u start atRoot)
        obtain ⟨v,reset,again,vi,vo,heapV⟩:=restart nonzero (show Finish frame g n bank dest bs w from last)
        exact ⟨b+1,v,by omega,.seq walk reset,again,ready.rawReady w v last valid again heapV,vi.trans wi,vo.trans wo⟩
    obtain ⟨b,v,bb,runRaw,again,live,vi,vo⟩:=rawExecution
    obtain ⟨c,w,cb,runLower,last,lower,wi,wo⟩:=native_walk_errata_catalog_handles_with_routing_fields.1 R frame
      (buckets g n) (projection g n) bank dest bs ids (ordered g n bs) (tail back lowerStage) (tail back lowerStage)
      (fun j=>tailCost stride (width bs j.1)) (fun j=>tailCost stride (pivotWidth j)) J v (ready.lowerWalk v again live)
    obtain ⟨z,reset,atStart,zi,zo,heapZ⟩:=restart nonzero (show Finish frame g n bank dest bs w from last)
    obtain ⟨e,d,eb,runSame,final,done,di,doo⟩:=native_walk_errata_catalog_handles_with_routing_fields.1 R frame
      (buckets g n) (projection g n) bank dest bs ids (ordered g n bs) .skip (tail back sameStage) (fun _=>0)
      (fun j=>tailCost stride (pivotWidth j)) K z (ready.sameWalk w z last lower atStart heapZ)
    refine ⟨a+(b+(c+(1+e))),d,?_,.seq prepare (.seq runRaw (.seq runLower (.seq reset runSame))),final,done,
      di.trans (zi.trans (wi.trans (vi.trans ui))),doo.trans (zo.trans (wo.trans (vo.trans uo)))⟩
    unfold work
    omega
  · intro back edit rawStage lowerStage sameStage
    have reset : rewind.room := by dsimp [rewind,Cmd.room,Expr.need];decide
    have rawRoom : (rawPass edit rawStage).room := by
      cases edit
      · trivial
      · exact ⟨native_walk_errata_catalog_handles_with_routing_fields.2 _ _
          (native_stage_errata_raw_handle.2 rawStage) (native_stage_errata_raw_handle.2 rawStage),reset⟩
    exact ⟨native_start_errata_preorder_walk.2,rawRoom,
      native_walk_errata_catalog_handles_with_routing_fields.2 _ _
        (native_stage_errata_tail_handle.2 back lowerStage) (native_stage_errata_tail_handle.2 back lowerStage),
      reset,native_walk_errata_catalog_handles_with_routing_fields.2 _ _ trivial (native_stage_errata_tail_handle.2 back sameStage)⟩
