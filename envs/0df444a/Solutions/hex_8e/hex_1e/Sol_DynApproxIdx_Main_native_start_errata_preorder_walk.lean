-- Prove2me | solution 1 for DynApproxIdx.Main.native_start_errata_preorder_walk
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T20:50:17.988033+00:00
-- url     : https://prove2.me/submissions/f12536ad-8c34-4f1c-bdbe-ce7bd5008d39

import Definitions.hex_02.hex_0f.Def_DynApproxIdx_Main_NativeErrataRoutedWalkStart
import Theorems.hex_c4.hex_7f.Thm_DynApproxIdx_Main_native_init_errata_depth_bucket_pass
import Theorems.hex_e4.hex_a8.Thm_DynApproxIdx_Main_native_reorder_errata_job_log_by_preorder
import Theorems.hex_75.hex_b0.Thm_DynApproxIdx_Main_native_errata_routing_preorder_addresses

open DynApproxIdx.Main DynApproxIdx.Main.NativeErrataRoutedWalkStart DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.NativePackedSymbolRouting (arenaEnd buckets projection queue nodes tags ranks other)
open DynApproxIdx.Main.NativeGroupAndRouteNumericTags (queueWords nodeWords)
open DynApproxIdx.Main.NativeNumericFormation (wordsAt)
open DynApproxIdx.Main.NativeErrataBucketPassStep (Cursor)
open DynApproxIdx.Main.NativeErrataCatalogVisit (layout)
open DynApproxIdx.Main.NativeErrataRoutingBuild (Job data)
set_option maxHeartbeats 1500000

private def val (R : ℕ) (s : NatState) (e : Expr) (x : ℕ) : Prop := e.eval s.mem=x ∧ e.small R s.mem
private theorem regVal {R} (s : NatState) (r v : ℕ) (small : r < 64) (eq : s.mem r=v) (fit : v < R) :
    val R s (reg r) v := ⟨eq,Or.inl small,eq ▸ fit⟩
private theorem putValue {R r e s v} (h : val R s e v) : BEval R (.set r e) s 1 (s.put r v) := by
  rw [←h.1]
  exact .set h.2
private theorem addVal {R s e f a b} (u : val R s e a) (v : val R s f b) : val R s (e+f) (a+b) := by
  refine ⟨?_,u.2,v.2⟩
  change e.eval s.mem+f.eval s.mem=_
  rw [u.1,v.1]
private theorem mulVal {R s e f a b} (u : val R s e a) (v : val R s f b) : val R s (e*f) (a*b) := by
  refine ⟨?_,u.2,v.2⟩
  change e.eval s.mem*f.eval s.mem=_
  rw [u.1,v.1]

private theorem readVal {R s e addr word} (loc : val R s e addr) (high : 128 ≤ addr)
    (atAddr : s.mem addr=word) (fit : word < R) : val R s (.load e) word := by
  refine ⟨(congrArg s.mem loc.1).trans atAddr,loc.2,?_,?_⟩
  · rw [loc.1]
    exact Or.inr high
  · rwa [loc.1,atAddr]


private theorem frameCell {R frame k word : ℕ} (u : NatState) (low : 128 ≤ frame) (fit : frame+k<R)
    (ptr : u.mem 63=frame) (stored : u.mem (frame+k)=word) (size : word<R) :
    val R u (localField k) word := by
  apply readVal (e:=NativeErrataCallFrame.address k) (addr:=frame+k) _ (by omega) stored size
  exact addVal (regVal u 63 _ (by decide) ptr (by omega)) ⟨rfl,by change k<R;omega⟩

private theorem countVal {R m : ℕ} (u : NatState) (wide : 2<R) (size : 2*m+1<R) (at44 : u.mem 44=m) :
    val R u logCount (2*m+1) :=
  addVal (mulVal ⟨rfl,by change 2<R;omega⟩ (regVal u 44 m (by decide) at44 (by omega))) ⟨rfl,by change 1<R;omega⟩

private theorem prepareScatter {R frame g n m dest : ℕ} (s : NatState)
    (low : 128 ≤ frame) (fit : frame+39<R) (gLow : 128 ≤ g) (area : arenaEnd g n<R)
    (totalFit : 2*m+1<R) (dFit : dest<R) (base : s.mem 63=frame) (gReg : s.mem 6=g)
    (nStored : s.mem (frame+34)=n) (destStored : s.mem (frame+38)=dest)
    (count : s.mem 44=m) (rootStored : s.mem (queue g n+2)=nodes g n) :
    ∃ d,BEval R toScatter s 4 d ∧ d.mem 40=queue g n ∧ d.mem 42=2*m+1 ∧ d.mem 43=dest ∧ d.mem 44=nodes g n ∧
      d.mem 63=s.mem 63 ∧ d.input=s.input ∧ d.output=s.output ∧ ∀j,128 ≤ j → d.mem j=s.mem j := by
  have shape : queue g n=g+36+7*n := by unfold queue buckets projection other ranks tags;omega
  have areaFit := area
  unfold arenaEnd nodes nodeWords queueWords at areaFit
  have gBound : g<R ∧ n<R ∧ 36<R ∧ 7<R := by rw [shape] at areaFit;omega
  have bounds : 128 ≤ queue g n ∧ nodes g n<R := by
    refine ⟨by omega,?_⟩
    unfold nodes queueWords
    omega
  let a:=s.put 40 (queue g n)
  let b:=a.put 42 (2*m+1)
  let c:=b.put 43 dest
  let d:=c.put 44 (nodes g n)
  have first : BEval R (.set 40 logPtr) s 1 a := by
    have addr : val R s logPtr (g+36+7*n) :=
      addVal (addVal (regVal s 6 g (by decide) gReg gBound.1) (show val R s 36 36 from ⟨rfl,gBound.2.2.1⟩))
        (mulVal (show val R s 7 7 from ⟨rfl,gBound.2.2.2⟩) (frameCell s low (by omega) base nStored gBound.2.1))
    exact putValue (shape.symm ▸ addr)
  have two : BEval R (.set 42 logCount) a 1 b :=
    putValue (countVal a (by omega) totalFit (by simpa [a,NatState.put] using count))
  have p63 : b.mem 63=frame := by simpa [a,b,NatState.put] using base
  have dStored : b.mem (frame+38)=dest := by
    simpa [a,b,NatState.put,Function.update_of_ne (by omega : frame+38≠40),Function.update_of_ne (by omega : frame+38≠42)] using destStored
  have three : BEval R (.set 43 (localField 38)) b 1 c :=
    putValue (frameCell b low (by omega) p63 dStored dFit)
  have qReg : c.mem 40=queue g n := by simp [a,b,c,NatState.put]
  have atRoot : c.mem (queue g n+2)=nodes g n := by
    have qLo:=bounds.1
    simpa [a,b,c,NatState.put,Function.update_of_ne (by omega : queue g n+2≠40),
      Function.update_of_ne (by omega : queue g n+2≠42),Function.update_of_ne (by omega : queue g n+2≠43)] using rootStored
  have four : BEval R (.set 44 (.load (reg 40+2))) c 1 d :=
    putValue (readVal (addVal (regVal c 40 _ (by decide) qReg (by omega)) ⟨rfl,by change 2<R;omega⟩)
      (by have := bounds.1;omega) atRoot bounds.2)
  refine ⟨d,.seq first (.seq two (.seq three (.seq four (.skip _)))),?_,?_,?_,?_,?_,rfl,rfl,?_⟩
  · simp [d,c,b,a,NatState.put]
  · simp [d,c,b,NatState.put]
  · simp [d,c,NatState.put]
  · simp [d,NatState.put]
  · simp [d,c,b,a,NatState.put]
  · intro j lj
    simp [d,c,b,a,NatState.put,Function.update_of_ne (by omega : j≠40),Function.update_of_ne (by omega : j≠42),
      Function.update_of_ne (by omega : j≠43),Function.update_of_ne (by omega : j≠44)]

private theorem prepareWalk {R frame tb start bank m dest : ℕ} (s : NatState)
    (floor : 128 ≤ frame) (fit : frame+39<R) (tableFit : tb<R) (destFit : dest<R) (countFit : 2*m+1<R)
    (pointer : Cursor frame tb 0 start bank m s) (whereAt : s.mem (frame+38)=dest) :
    ∃ d,BEval R toWalk s 3 d ∧ layout frame dest tb start bank 0 (2*m+1) d ∧
      d.input=s.input ∧ d.output=s.output ∧ ∀j,128 ≤ j → d.mem j=s.mem j := by
  obtain ⟨base,table,zero,startAt,bankAt,total⟩:=pointer
  let u:=s.put 3 tb
  let v:=u.put 40 dest
  let d:=v.put 44 (2*m+1)
  have one : BEval R (.set 3 (reg 40)) s 1 u :=
    putValue (regVal s 40 _ (by decide) table tableFit)
  have wordAt : u.mem (frame+38)=dest := by
    simpa [u,NatState.put,Function.update_of_ne (by omega : frame+38≠3)] using whereAt
  have two : BEval R (.set 40 (localField 38)) u 1 v :=
    putValue (frameCell u floor (by omega) (by simpa [u,NatState.put] using base) wordAt destFit)
  have three : BEval R (.set 44 logCount) v 1 d := putValue (countVal v (by omega) countFit (by simpa [v,u,NatState.put] using total))
  refine ⟨d,.seq one (.seq two (.seq three (.skip _))),?_,rfl,rfl,?_⟩
  · exact ⟨by simpa [d,v,u,NatState.put] using base,by simp [d,v,u,NatState.put],by simp [d,v,NatState.put],
      by simpa [d,v,u,NatState.put] using zero,by simpa [d,v,u,NatState.put] using startAt,
      by simpa [d,v,u,NatState.put] using bankAt,by simp [d,NatState.put]⟩
  · intro j low
    simp [d,v,u,NatState.put,Function.update_of_ne (by omega : j≠3),Function.update_of_ne (by omega : j≠40),
      Function.update_of_ne (by omega : j≠44)]

private theorem queueLen (qs : List Job) : (data qs).length=3*qs.length := by
  induction qs with
  | nil => rfl
  | cons q qs ih => change (q.1.words++data qs).length=3*(qs.length+1);simp [NativeErrataRoutingNode.Task.words,ih];omega

theorem solution : NativeErrataRoutedWalkStart.Spec := by
  constructor
  · intro R frame g n bank dest bs trace s ready
    obtain ⟨low,fit,gLow,area,bankFit⟩:=ready.limits
    obtain ⟨length,traceFit⟩:=ready.finite
    obtain ⟨destLow,destFit⟩:=ready.destination
    obtain ⟨ptr,base,nAt,dAt,bAt⟩:=ready.indexed
    have capBs : bs.length<R := by omega
    obtain ⟨u,prep,controls,u6,ui,uo,heapU⟩:=native_init_errata_depth_bucket_pass.1 R frame g n bank bs trace s
      low (by omega) gLow area bankFit capBs ptr base nAt bAt ready.traceValid ready.recorded
    have qLow : 128 ≤ queue g n := by unfold queue buckets projection other ranks tags;omega
    have rootField : s.mem (queue g n+2)=nodes g n := by
      have source := ready.recorded
      have walk := ready.traceValid
      cases walk with
      | step _ _ _ tail _ _ =>
        have fit : 2 < (data (root g n bs::tail)).length := by simp [data,root,NativeErrataRoutingBuild.rootTask,NativeErrataRoutingNode.Task.words]
        simpa [data,root,NativeErrataRoutingBuild.rootTask,NativeErrataRoutingNode.Task.words] using source 2 fit
    obtain ⟨v,pick,q42,n42,d43,n44,v63,vi,vo,heapV⟩:=prepareScatter u low fit gLow area
      (by omega : 2*bs.length+1<R) (by omega : dest<R) controls.1 u6 ((heapU _ (by omega)).trans nAt)
      ((heapU _ (by omega)).trans dAt) controls.2.2.2.2.2 ((heapU _ (by omega)).trans rootField)
    have lengthOrd : (ordered g n bs).length=trace.length := ready.tracePerm.length_eq.symm
    have rangeEq := native_errata_routing_preorder_addresses.2.1 _ _ _ _ ready.shape
    have shape : (ordered g n bs).map NativeErrataJobOrder.center=List.range' (nodes g n) (ordered g n bs).length 4 := by
      rw [lengthOrd,length]
      exact rangeEq
    have queueAt : wordsAt v.mem (queue g n) (data trace) :=
      fun i ib=>(heapV _ (by omega)).trans ((heapU _ (by omega)).trans (ready.recorded i ib))
    have valid : NativeErrataJobScatter.Input R (queue g n) dest (nodes g n) trace (ordered g n bs) v :=
      ⟨qLow,ready.queueFit,destLow,by rwa [lengthOrd],by simpa only [lengthOrd] using ready.separate,by unfold arenaEnd at area;omega,
        ready.fields,shape,ready.tracePerm,queueAt,⟨q42,n42.trans length.symm,d43,n44⟩⟩
    obtain ⟨a,w,ab,scatter,table,_,wi,wo,heapW⟩:=native_reorder_errata_job_log_by_preorder.1 R (queue g n) dest
      (nodes g n) trace (ordered g n bs) v valid
    have preserve (j : ℕ) (jLo : 128 ≤ j) (apart : j<dest ∨ dest+3*trace.length≤j) : w.mem j=s.mem j := by
      refine (heapW _ ?_ (by rwa [lengthOrd])).trans ((heapV j jLo).trans (heapU j jLo))
      simp [NativeErrataJobScatter.scratch,NativeErrataJobScatterRow.scratch]
      omega
    have w63 : w.mem 63=frame := by
      exact (heapW _ (by decide) (Or.inl (by omega))).trans (v63.trans controls.1)
    have fieldsAt (j : ℕ) (h : j∈[frame+32,frame+34,frame+38,g+13]) : w.mem j=s.mem j := by
      have h' := h
      simp at h'
      exact preserve j (by omega) (ready.immutable _ h)
    have writeLog : wordsAt w.mem (queue g n) (data trace) := by
      intro i ib
      have len := queueLen trace
      have apart : queue g n+i<dest ∨ dest+3*trace.length≤queue g n+i := by have := ready.separate;omega
      exact (preserve _ (by omega) apart).trans (ready.recorded i ib)
    obtain ⟨e,reload,eControls,_,ei,eo,heapE⟩:=native_init_errata_depth_bucket_pass.1 R frame g n bank bs trace w
      low (by omega) gLow area bankFit capBs w63 ((fieldsAt _ (by simp)).trans base)
      ((fieldsAt _ (by simp)).trans nAt) ((fieldsAt _ (by simp)).trans bAt) ready.traceValid writeLog
    have tFit : buckets g n<R := by unfold arenaEnd nodes queue at area;omega
    obtain ⟨d,start,last,di,doo,heapD⟩:=prepareWalk e low fit tFit (by omega : dest<R)
      (by omega : 2*bs.length+1<R) eControls ((heapE _ (by omega)).trans ((fieldsAt _ (by simp)).trans dAt))
    refine ⟨7+(4+(a+(7+3))),d,by omega,.seq prep (.seq pick (.seq scatter (.seq reload start))),by rwa [lengthOrd,length],
      ?_,di.trans (ei.trans (wi.trans (vi.trans ui))),doo.trans (eo.trans (wo.trans (vo.trans uo))),?_⟩
    · intro i ib
      exact (heapD _ (by omega)).trans ((heapE _ (by omega)).trans (table i ib))
    · intro j jLo apart
      exact (heapD _ jLo).trans ((heapE _ jLo).trans (preserve j jLo apart))
  · refine ⟨native_init_errata_depth_bucket_pass.2,?_,native_reorder_errata_job_log_by_preorder.2,
      native_init_errata_depth_bucket_pass.2,?_⟩
    · dsimp [toScatter,cmds,localField,logPtr,logCount,NativeErrataCallFrame.address,Cmd.room,Expr.need]
      decide
    · dsimp [toWalk,cmds,localField,logCount,NativeErrataCallFrame.address,Cmd.room,Expr.need]
      decide
