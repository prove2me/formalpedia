-- Prove2me | solution 1 for DynApproxIdx.Main.native_push_errata_child_queues
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T20:44:41.804637+00:00
-- url     : https://prove2.me/submissions/7138183d-b7ab-4052-b5dd-d455ea1d81ee

import Definitions.hex_60.hex_fc.Def_DynApproxIdx_Main_NativeErrataChildQueues
import Theorems.hex_f2.hex_0e.Thm_DynApproxIdx_Main_native_save_and_restore_errata_call_frame
import Theorems.hex_72.hex_1f.Thm_DynApproxIdx_Main_native_push_ordered_errata_children

open DynApproxIdx.Main DynApproxIdx.Main.NativeErrataChildQueues DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.NativeNumericFormation (wordsAt)
open DynApproxIdx.Main.NativeErrataTaskStackIO (slot layout)
open DynApproxIdx.Main.NativeErrataResidentTaskStack (Resident Stored descriptor)
open DynApproxIdx.Main.NativeErrataPushChildren (QueueAt)
set_option maxHeartbeats 1500000

private theorem restoreControls {R frame k : ℕ} {rs xs : List ℕ} {s : NatState}
    (space : 128 ≤ frame) (fit : frame+k+rs.length < R) (base : s.mem 63=frame)
    (eq : xs.length=rs.length) (nd : rs.Nodup) (range : ∀ r∈rs,r < 63) (values : ∀ x∈xs,x < R)
    (stored : wordsAt s.mem (frame+k) xs) :
    ∃ d,BEval R (NativeErrataCallFrame.restore k rs) s rs.length d ∧
      rs.map d.mem=xs ∧ d.mem 63=frame ∧ d.input=s.input ∧ d.output=s.output ∧
      (∀ j,j∉rs → d.mem j=s.mem j) := by
  obtain ⟨d,run,valuesD,baseD,ip,ot,preserve⟩:=native_save_and_restore_errata_call_frame.2.1 R frame k rs xs s
    space fit base eq nd range values stored
  refine ⟨d,run,?_,baseD,ip,ot,?_⟩
  · apply List.ext_getElem?
    intro i
    by_cases inRange : i < rs.length
    · have h : i < xs.length := by omega
      rw [List.getElem?_map,List.getElem?_eq_getElem inRange,List.getElem?_eq_getElem h]
      exact congrArg some (valuesD i rs[i] xs[i] (List.getElem?_eq_getElem inRange) (List.getElem?_eq_getElem h))
    · have h : ¬ i < xs.length := by omega
      rw [List.getElem?_map,List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]
      rfl
  · exact preserve

private theorem small (r : ℕ) (h : r∈([58,60] : List ℕ)) : r < 63 := by simp at h;omega

private theorem keepValid {R frame base slots : ℕ} {u v : NatState} {q : Queue}
    (low : 128 ≤ frame) (fits : Valid R frame base slots u q)
    (carry : ∀j,128 ≤ j → (j < base ∨ slot base slots ≤ j) → v.mem j=u.mem j) : Valid R frame base slots v q := by
  obtain ⟨floor,room,where_,endAt,head,data,source,values⟩:=fits
  refine ⟨floor,room,where_,endAt,head,?_,?_,values⟩
  · intro j jb
    change j < 2 at jb
    exact (carry _ (by omega) (by omega)).trans (data j jb)
  · intro i x seen j jb
    have bound : i < q.children.length := (List.getElem?_eq_some_iff.mp seen).choose
    have len : j < 6 := jb
    have lo : q.base ≤ slot q.base i+j := by unfold slot;omega
    have hi : slot q.base i+j < slot q.base q.children.length := by unfold slot;omega
    exact (carry _ (by omega) (by omega)).trans (source i x seen j jb)

theorem solution : NativeErrataChildQueues.Spec := by
  constructor
  · intro R frame base qs
    induction qs with
    | nil =>
      intro stack s _ _ _ _ ready data _
      exact ⟨s,.skip s,ready,data,rfl,rfl,fun _ _ _=>rfl⟩
    | cons q qs ih =>
      intro stack s frameLo frameFit baseLo slots ready source known
      have allCount : total (q::qs)=q.children.length+total qs := rfl
      obtain ⟨qLo,qFit,disjoint,headerFit,headerSafe,inputs,qData,qVals⟩:=known q (by simp)
      have raw : q.base+6*q.children.length<R := qFit
      have args (v : ℕ) (h : v∈([q.base,q.children.length] : List ℕ)) : v<R := by simp at h;omega
      obtain ⟨u,restore,controls,f63,ui,uo,heapU⟩:=restoreControls
        (R:=R) (frame:=frame) (k:=q.offset) (rs:=[58,60]) (xs:=[q.base,q.children.length]) frameLo headerFit
        ready.2.2 rfl (by decide) small args inputs
      have regs : u.mem 58=q.base ∧ u.mem 60=q.children.length := by simpa using controls
      have readyU : layout base stack.length frame u :=
        ⟨(heapU 59 (by decide)).trans ready.1,(heapU 61 (by decide)).trans ready.2.1,f63⟩
      have sameU (j : ℕ) (lo : 128 ≤ j) : u.mem j=s.mem j := heapU j (fun h=>by have := small j h;omega)
      have beforeU : Stored base u stack := fun i x hx j jb=>(sameU _ (by unfold slot;omega)).trans (source i x hx j jb)
      have qU : QueueAt q.base u q.children := fun i x hx j jb=>(sameU _ (by unfold slot;omega)).trans (qData i x hx j jb)
      have reach : slot base (q.children.length+stack.length) < R := by unfold slot at *;omega
      have aside : slot base (q.children.length+stack.length) ≤ q.base ∨ slot q.base q.children.length ≤ base := by
        unfold slot at *;omega
      obtain ⟨v,push,regsV,dataV,_,_,vi,vo,heapV⟩:=native_push_ordered_errata_children.1 R base q.base frame
        q.children stack u baseLo qLo qFit reach frameFit aside readyU regs.1 regs.2 qU beforeU qVals
      have remain : total qs+(q.children++stack).length=total (q::qs)+stack.length := by rw [List.length_append,allCount];omega
      have restValid (t : Queue) (hit : t∈qs) : Valid R frame base (total qs+(q.children++stack).length) v t := by
        rw [remain]
        refine keepValid frameLo (known t (List.mem_cons_of_mem _ hit)) ?_
        intro j lo aside
        have off : j < slot base stack.length ∨ slot base (q.children.length+stack.length) ≤ j := by unfold slot at *;omega
        exact (heapV j lo off).trans (sameU j lo)
      obtain ⟨d,more,regsD,dataD,di,doo,heapD⟩:=ih (q.children++stack) v frameLo frameFit baseLo (by rwa [remain])
        regsV dataV restValid
      have run : BEval R (program ((q::qs).map Queue.offset)) s
          ((2+(21*q.children.length+1))+((qs.map (fun q=>21*q.children.length+3)).sum)) d :=
        .seq (.seq restore push) more
      have duration : (2+(21*q.children.length+1))+((qs.map (fun q=>21*q.children.length+3)).sum)=
          ((q::qs).map (fun q=>21*q.children.length+3)).sum := by simp;omega
      have order : finalOrder qs (q.children++stack)=finalOrder (q::qs) stack := by
        simp [finalOrder,List.reverse_cons,List.flatMap_append,List.append_assoc]
      refine ⟨d,duration ▸ run,order ▸ regsD,order ▸ dataD,di.trans (vi.trans ui),doo.trans (vo.trans uo),?_⟩
      intro j lo other
      have oldOff : j < slot base stack.length ∨ slot base (q.children.length+stack.length) ≤ j := by
        unfold slot at *;omega
      have newOff : j < slot base (q.children++stack).length ∨ slot base (total qs+(q.children++stack).length) ≤ j := by
        rw [remain,List.length_append]
        unfold slot at *;omega
      exact (heapD _ lo newOff).trans ((heapV _ lo oldOff).trans (sameU j lo))
  · intro os
    induction os with
    | nil => trivial
    | cons o os ih => exact ⟨⟨(native_save_and_restore_errata_call_frame.2.2 o [58,60] small).2,
        native_push_ordered_errata_children.2⟩,ih⟩
