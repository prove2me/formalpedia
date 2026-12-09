-- Prove2me | solution 1 for DynApproxIdx.Main.native_fifo_unallocated_lane_is_fresh
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T20:07:20.05109+00:00
-- url     : https://prove2.me/submissions/6acc38e3-dd84-44bc-a812-6b8c97b98659

import Theorems.hex_fa.hex_94.Thm_DynApproxIdx_Main_native_fifo_physical_coin_history

open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.NativeFIFO

private theorem boundaries (k : ℕ) (σ : List Op) (i : ℕ) :
    (phaseStarts k σ i).1 ≤ (phaseStarts k σ i).2 ∧ (phaseStarts k σ i).2 ≤ i:=by
  induction i with
  | zero=>simp [phaseStarts]
  | succ i ih=>
    obtain ⟨u,v,h⟩ : ∃ u v,phaseStarts k σ i=(u,v):=⟨_,_,(Prod.eta _).symm⟩
    rw [h] at ih
    simp only [phaseStarts,h]
    split <;> simp_all <;> omega
private theorem labelBound (R : Program) (cap slice k : ℕ) (σ : List Op) (i pc : ℕ):
    laneAt R cap slice k σ i pc ≤ max 1 i:=by
  have order:=boundaries k σ (i-1)
  unfold laneAt;dsimp only;split
  · unfold liveScript;dsimp only;split <;>omega
  · change (phaseStarts k σ (i-1)).2+1 ≤ max 1 i;omega
private theorem nextOp {w : ℕ} (L : BankProgram) (ops : List (List ℕ)) (last : ℕ) (ω : ℕ→BitVec w) (s : HostCursor w) :
    s.operation ≤ (hostTick L ops last ω s).operation:=by
  unfold hostTick;split
  · split
    · split <;>simp
    · exact le_rfl
  · exact le_rfl
private theorem prevOp {w : ℕ} (L : BankProgram) (ops : List (List ℕ)) (last : ℕ) (ω : ℕ→BitVec w) (s : HostCursor w) :
    Monotone (fun i=>((hostTick L ops last ω)^[i] s).operation):=by
  apply monotone_nat_of_le_succ
  intro i;rw [Function.iterate_succ_apply'];apply nextOp

theorem solution (scan : OracleScanSpec) (R : Program) (cap slice k : ℕ) (σ : List Op) (last w : ℕ)
    (ω v : ℕ→BitVec w) (paired:DemandMatches (demand R cap slice k σ last w) ω v) :
    let L:=program R cap slice;let init:=initialCursor w k;let tick:=hostTick L (σ.map Op.words) last ω
    let seen:=fun r=>(virtualLanes (oracle R cap slice k σ last w) init v r).seen
    ∀ t id,max 1 (tick^[t] init).operation < id → seen (tick^[t] init).machine.cpu.coinPos id=0:=by
  intro L init tick seen t id fresh
  let tag:=laneAt R cap slice k σ;let host:=fun j=>tick^[j] init
  let used:=((List.range t).filter fun j=>coinHere L (host j)).map (fun j=>tag (host j).operation (host j).machine.cpu.pc)
  obtain ⟨len,counts,_,_⟩:=native_fifo_physical_coin_history scan L (σ.map Op.words) last tag init rfl ω v paired t
  change (host t).machine.cpu.coinPos=used.length at len
  change ∀ j,seen used.length j=used.count j at counts
  change seen (host t).machine.cpu.coinPos id=0;rw [len,counts]
  apply List.count_eq_zero_of_not_mem
  intro word
  obtain ⟨j,hj,equal⟩:=List.mem_map.mp word
  have bound:=labelBound R cap slice k σ (host j).operation (host j).machine.cpu.pc
  change tag (host j).operation (host j).machine.cpu.pc ≤ _ at bound;rw [equal] at bound
  have jt:=List.mem_range.mp (List.mem_filter.mp hj).1
  have monotone:(host j).operation ≤ (host t).operation:=prevOp L (σ.map Op.words) last ω init (by omega)
  change max 1 (host t).operation < id at fresh;omega
