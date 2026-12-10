-- Prove2me | solution 1 for DynApproxIdx.Main.native_raw_query_fixed_workspace
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T17:44:19.011707+00:00
-- url     : https://prove2.me/submissions/f2f85fdc-b4a1-4f64-9275-da2e20c14b62
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_02.hex_50.Def_DynApproxIdx_Main_NativeRawSearchSpace
import Theorems.hex_c3.hex_28.Thm_DynApproxIdx_Main_native_command_fixed_store_space
import Theorems.hex_81.hex_eb.Thm_DynApproxIdx_Main_native_exact_raw_query_search
import Theorems.hex_55.hex_76.Thm_DynApproxIdx_Main_exact_raw_query_answers
open DynApproxIdx.Main DynApproxIdx.Main.NativeRawSearchSpace DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.NativeFragmentSplit (assigns)
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private theorem addrStore (tmp slot : ℕ) (low : 128 ≤ tmp) (bounds : 20 ≤ slot ∧ slot < 28)
    (value : Expr) (m : ℕ→ℕ) (base : m 37=tmp) :
    let a:=(NativeApproximateStart.addr slot).eval m
    a ∈ workspace tmp ∧ Function.update m a (value.eval m) 37=tmp := by
  change m 37+slot ∈ workspace tmp ∧ Function.update m (m 37+slot) (value.eval m) 37=tmp
  refine ⟨?_,?_⟩
  · rw [workspace,Finset.mem_Ico,base]
    omega
  · rw [Function.update_of_ne (by omega : 37≠m 37+slot)]
    exact base

private theorem fixedStores (tmp : ℕ) (low : 128 ≤ tmp) :
    CommandStoreFrame.Safe (fun m=>m 37=tmp) (workspace tmp) NativeRawSearch.program := by
  dsimp only [NativeRawSearch.program,NativeRawSearch.loop,NativeRawSearch.step,NativeRawSearch.prepare,
    NativeRawSearch.publish,NativeRawSearch.reportHit,NativeRawApproximateStart.program,
    NativeRawApproximateStart.loop,NativeRawApproximateStart.step,NativeApproximateStart.save,
    NativeApproximateStart.power,NativeApproximateStart.powerLoop,NativeApproximateStart.reset,NativeApproximateStart.restore,
    NativeApproximateStart.record,NativeApproximateStart.stores,NativeApproximateStart.put,
    NativeRawApproximatePath.program,NativeRawApproximatePath.loop,NativeRawApproximatePath.step,
    NativeApproximatePath.stage,NativeApproximatePath.handle,NativeApproximatePath.miss,
    NativeApproximatePath.choices,NativeApproximatePath.shift,NativeRawPrefix.program,NativeRawPrefix.loop,
    NativeRawPrefix.next,NativeRawPrefix.stop,assigns,cmds,List.foldr,incr,CommandStoreFrame.Safe]
  repeat' apply And.intro
  all_goals first
    | exact True.intro
    | intro m regBase
      exact addrStore tmp _ low (by decide) _ m regBase
    | intro m regBase
      rw [Function.update_of_ne (by decide : (37:ℕ) ≠ _)]
      exact regBase

theorem solution : NativeRawSearchSpace.Spec := by
  intro σ bits tmp a b k P T κ s low room kfit scripts base arg wide R η pc c atPC code start
  let cmd:=NativeRawSearch.program
  have n:=native_exact_raw_query_search.1
  obtain ⟨i,d,cost,run,ip,out,_,_⟩:=n.1 _ _ _ _ _ P T κ s low room kfit scripts base arg
  obtain ⟨j,jb,endP,syn,_,early,space⟩:=native_command_fixed_store_space cmd σ bits (fun m=>m 37=tmp) (workspace tmp)
    s d i base.temp (fixedStores tmp low) n.2 wide run R η pc c atPC code start
  have card : (workspace tmp).card=8 := by simp [workspace]
  refine ⟨j,_,jb.trans (Nat.mul_le_mul_left _ cost),exact_raw_query_answers.2 k P T κ,endP,
    syn.input.trans (ip.trans start.input.symm),syn.output.trans (by rw [out,←start.output];rfl),
    fun l hl=>(early l hl).2.2,?_⟩
  intro l hl
  obtain ⟨tape,heap,used⟩:=space l hl
  exact ⟨tape,heap,by simpa [card] using used⟩
