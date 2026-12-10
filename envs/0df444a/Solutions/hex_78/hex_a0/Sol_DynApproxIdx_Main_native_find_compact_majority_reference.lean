-- Prove2me | solution 1 for DynApproxIdx.Main.native_find_compact_majority_reference
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T17:47:13.565115+00:00
-- url     : https://prove2.me/submissions/13b4d917-780e-4d58-af9d-ad81126fc6b5

import Definitions.hex_a6.hex_07.Def_DynApproxIdx_Main_NativeCompactMajorityControl
import Theorems.hex_96.hex_e6.Thm_DynApproxIdx_Main_native_execute_compact_majority_step
import Theorems.hex_a2.hex_ce.Thm_DynApproxIdx_Main_indexed_compact_majority_reference

open DynApproxIdx.Main DynApproxIdx.Main.NativeCompactMajorityControl DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.NativeRopePrefix (value put slot)
open DynApproxIdx.Main.NativeLexCatalogOrder (Key)
open DynApproxIdx.Main.NativeCompactMajorityStep (State rawKeys Held)
open DynApproxIdx.Main.CompactMajorityReference (Window amount)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private def val (R : ℕ) (s : NatState) (e : Expr) (x : ℕ) : Prop :=
  e.eval s.mem=x ∧ e.small R s.mem
private theorem stored {R g : ℕ} (s : NatState) (r v : ℕ) (r6 : s.mem 6=g) (rlo : 128 ≤ g)
    (room : g+r < R) (hit : s.mem (g+r)=v) (fit : v < R) :
    val R s (value r) v := by
  have addr : (slot r).eval s.mem=g+r := by change s.mem 6+r=g+r;rw [r6]
  refine ⟨?_,?_,?_,?_⟩
  · change s.mem ((slot r).eval s.mem)=v
    rw [addr,hit]
  · exact ⟨⟨Or.inl (by decide),r6 ▸ (by omega)⟩,by change r < R;omega⟩
  · rw [addr]
    exact Or.inr (by omega)
  · rw [addr,hit]
    exact fit

private theorem regVal {R} (s : NatState) (r v : ℕ) (small : r < 64) (eq : s.mem r=v) (fit : v < R) :
    val R s (reg r) v := ⟨eq,Or.inl small,eq ▸ fit⟩

private theorem putValue {R r e s v} (h : val R s e v) : BEval R (.set r e) s 1 (s.put r v) := by
  rw [←h.1]
  exact .set h.2


private theorem storeValue {R g} (s : NatState) (j : ℕ) (e : Expr) (x : ℕ) (high : 128 ≤ g) (fit : g+j < R)
    (r6 : s.mem 6=g) (ok : val R s e x) :
    BEval R (put j e) s 1 (s.put (g+j) x) := by
  have loc : (slot j).eval s.mem=g+j := by change s.mem 6+j=g+j;rw [r6]
  have small : (slot j).small R s.mem := ⟨(regVal s 6 g (by decide) r6 (by omega)).2,by change j < R;omega⟩
  have ext : Outside 64 ((slot j).eval s.mem) := by rw [loc];exact Or.inr (by omega)
  change BEval R (.store (slot j) e) s 1 (s.put (g+j) x)
  rw [←loc,←ok.1]
  exact .store small ext ok.2

private theorem lcpBound (a b : List ℕ) : ErrataDivergence.lcp a b ≤ a.length := by
  induction a generalizing b with
  | nil => simp [ErrataDivergence.lcp]
  | cons x a ih =>
    cases b with
    | nil => simp [ErrataDivergence.lcp]
    | cons y b =>
      by_cases eq:x=y
      · have tail := ih b
        simp [ErrataDivergence.lcp,eq]
        omega
      · simp [ErrataDivergence.lcp,eq]



private theorem stopGate {R g : ℕ} (back : Bool) (s : NatState) (glo : 128 ≤ g) (room : g+30<R)
    (base : s.mem 6=g) (endFlag : s.mem (g+28)=0) :
    BEval R (NativeCompactMajorityControl.loop back) s 1 s := by
  have r:=stored (R:=R) s 28 0 base glo (by omega) endFlag (by omega)
  exact .stop ⟨by change 0<R;omega,r.2⟩ (by rw [r.1];exact le_rfl)

private theorem activeGate {R g : ℕ} (s : NatState) (glo : 128 ≤ g) (room : g+30<R)
    (base : s.mem 6=g) (flag : s.mem (g+28)=1) :
    (0:Expr).small R s.mem ∧ (value 28).small R s.mem ∧
    (0:Expr).eval s.mem<(value 28).eval s.mem := by
  have r:=stored (R:=R) s 28 1 base glo (by omega) flag (by omega)
  exact ⟨by change 0<R;omega,r.2,by rw [r.1];change 0<1;decide⟩

private theorem drive {back σ g h q table pieces depth allowance parts name inv ys I root}
    (input : Input back σ g h q table pieces depth allowance parts name inv ys I root)
    (fuel : ℕ) (v : Window) (s : NatState) (correct : AbsoluteMajorityWindow.Valid (rawKeys back ys) v)
    (fit : amount v≤fuel) (iv : I s) (state : State g v true s) :
    let r:=CompactMajorityReference.find (rawKeys back ys) fuel v
    ∃ (cost : ℕ) (d : NatState),cost ≤ visitCost pieces parts*fuel+(allowance+6)*r.2+1 ∧
      BEval (cap σ) (NativeCompactMajorityControl.loop back) s cost d ∧
      d.mem (g+20)=r.1.1 ∧ d.mem (g+22)=r.1.2 ∧ d.mem (g+28)=0 ∧ I d ∧ d.input=s.input ∧ d.output=s.output ∧
      ∀j,Held g h q j → d.mem j=s.mem j := by
  intro r
  induction fuel generalizing v s with
  | zero =>
    have hv:=correct.1
    unfold amount at fit
    omega
  | succ f ih =>
    let keys:=rawKeys back ys
    let child:=CompactMajorityReference.branch keys v
    obtain ⟨x,y,m,J,loaded,slices⟩:=input.decoded v s iv state correct
    obtain ⟨i,u,ib,visit,su,ip,ot,preserve,descends⟩:=native_execute_compact_majority_step.1
      back σ g h q table pieces depth allowance name inv x y m ys v J s loaded
    change i ≤ 41+(pieces+4)*(x.slices.length+y.slices.length)+(allowance+6)*child.probes at ib
    have bill : i+1 ≤ visitCost pieces parts+(allowance+6)*child.probes := by
      have := Nat.mul_le_mul_left (pieces+4) slices
      unfold visitCost
      omega
    have ready := activeGate s input.low input.room state.1 state.2.2.2.2
    have iu := input.stable s u iv preserve
    cases decision : child.next with
    | none =>
      have eq : r=((v.lo,v.offset+child.common),1+child.probes) := by simp [r,CompactMajorityReference.find,child,keys,decision]
      rw [eq]
      have stopped : State g ⟨v.lo,v.hi,v.offset+child.common⟩ false u := by
        change State g (NativeCompactMajorityStep.result keys v child) child.next.isSome u at su
        simpa [NativeCompactMajorityStep.result,decision] using su
      obtain ⟨base,lo,hi,prefixLen,flag⟩:=stopped
      have done := stopGate back u input.low input.room base flag
      refine ⟨1+i+1,u,?_,.more ⟨ready.1,ready.2.1⟩ ready.2.2 visit done,lo,prefixLen,flag,iu,ip,ot,preserve⟩
      simp only [Nat.mul_succ,Nat.mul_add,Nat.mul_one]
      omega
    | some w =>
      have eq : r=((CompactMajorityReference.find keys f w).1,1+child.probes+(CompactMajorityReference.find keys f w).2) := by
        simp [r,CompactMajorityReference.find,child,keys,decision]
      rw [eq]
      have still : State g w true u := by
        change State g (NativeCompactMajorityStep.result keys v child) child.next.isSome u at su
        simpa [NativeCompactMajorityStep.result,decision] using su
      obtain ⟨ok,shorter⟩:=descends w decision
      obtain ⟨k,d,before,tail,lo,prefixLen,flag,final,di,doo,frame⟩:=ih w u ok (by omega) iu still
      refine ⟨1+i+k,d,?_,.more ⟨ready.1,ready.2.1⟩ ready.2.2 visit tail,lo,prefixLen,flag,final,di.trans ip,doo.trans ot,
        fun j h=>(frame j h).trans (preserve j h)⟩
      simp only [Nat.mul_succ,Nat.mul_add,Nat.mul_one]
      change k ≤ visitCost pieces parts*f+(allowance+6)*(CompactMajorityReference.find keys f w).2+1 at before
      omega

private theorem boot {R g n : ℕ} (s : NatState) (glo : 128 ≤ g) (room : g+30<R) (nf : n<R)
    (base : s.mem 6=g) (count : s.mem (g+25)=n) :
    ∃ d,BEval R NativeCompactMajorityControl.init s 4 d ∧ State g ⟨0,n,0⟩ false d ∧
      d.mem (g+25)=n ∧ d.input=s.input ∧ d.output=s.output ∧
      ∀j,NativeMajorityChoose.Held g j → d.mem j=s.mem j := by
  let a:=s.put (g+20) 0
  let b:=a.put (g+21) n
  let c:=b.put (g+22) 0
  let d:=c.put (g+28) 0
  have zero (u : NatState) : val R u 0 0 := ⟨rfl,by change 0<R;omega⟩
  have pop (j : ℕ) (u : NatState) (fit : g+j<R) (r : u.mem 6=g) := storeValue u j 0 0 glo fit r (zero u)
  have ga : a.mem 6=g := by simpa [a,NatState.put,Function.update_of_ne (by omega : 6≠g+20)] using base
  have gb : b.mem 6=g := by simpa [b,NatState.put,Function.update_of_ne (by omega : 6≠g+21)] using ga
  have gc : c.mem 6=g := by simpa [c,NatState.put,Function.update_of_ne (by omega : 6≠g+22)] using gb
  have read : a.mem (g+25)=n := by simpa [a,NatState.put,Function.update_of_ne (by omega : g+25≠g+20)] using count
  have two : BEval R (put 21 (value 25)) a 1 b := storeValue a 21 _ n glo (by omega) ga
    (stored (R:=R) a 25 n ga glo (by omega) read nf)
  have frame (j : ℕ) (hold : NativeMajorityChoose.Held g j) : d.mem j=s.mem j := by
    rcases hold with ⟨ha,hb,hc,hd⟩
    simp [d,c,b,a,NatState.put,Function.update_of_ne ha,Function.update_of_ne hb,Function.update_of_ne hc,Function.update_of_ne hd]
  refine ⟨d,.seq (pop 20 s (by omega) base) (.seq two (.seq (pop 22 b (by omega) gb) (.seq (pop 28 c (by omega) gc) (.skip _)))),
    ⟨(frame _ (by unfold NativeMajorityChoose.Held;omega)).trans base,?_,?_,?_,?_⟩,
    (frame _ (by unfold NativeMajorityChoose.Held;omega)).trans count,rfl,rfl,frame⟩
  · simp [d,c,b,a,NatState.put]
  · simp [d,c,b,NatState.put]
  · simp [d,c,NatState.put]
  · simp [d,NatState.put]

theorem solution : NativeCompactMajorityControl.Spec := by
  constructor
  · intro back σ g h q table pieces depth allowance parts name inv ys I s info keys r
    let n:=ys.length
    let v : Window := ⟨0,n,0⟩
    have size : keys.size=n := by simp [keys,rawKeys,n]
    have ordered : ∀ i j (a:i < keys.size) (b:j < keys.size),i≤j → keys[i]≤keys[j] := by
      intro i j a b ij
      have prior:=info.sorted i j ij b
      change (keys[i]?.getD []) ≤ (keys[j]?.getD []) at prior
      simpa only [Array.getElem?_eq_getElem a,Array.getElem?_eq_getElem b,Option.getD_some] using prior
    obtain ⟨result,rank,ticks⟩:=indexed_compact_majority_reference keys ordered
    change (keys[(CompactMajorityReference.find keys keys.size ⟨0,keys.size,0⟩).1.1]?.getD []).take
      (CompactMajorityReference.find keys keys.size ⟨0,keys.size,0⟩).1.2=MajorityReference.heavy keys.toList at result
    rw [size] at result rank ticks
    change (keys[r.1.1]?.getD []).take r.1.2=MajorityReference.heavy keys.toList at result
    change 0<n → r.1.1<n at rank
    change r.2≤n*(1+2*Nat.clog 2 (n+1)) at ticks
    obtain ⟨u,first,state,nU,ui,uo,uf⟩:=boot s info.low info.room info.sizeFit info.base info.size
    have frameU (j : ℕ) (h : Held g h q j) : u.mem j=s.mem j := uf j h.2.2.2
    have iu:=info.stable s u info.core frameU
    let R:=cap σ
    have room:=info.room
    have length := stored (R:=R) u 25 n state.1 info.low (by omega) nU info.sizeFit
    have zero : (0:Expr).small R u.mem := by change 0<R;omega
    by_cases non : 0<n
    · let w:=u.put (g+28) 1
      have put : BEval R (NativeRopePrefix.put 28 1) u 1 w :=
        storeValue u 28 _ 1 info.low (by omega) state.1 ⟨rfl,by change 1<R;omega⟩
      have keep (j : ℕ) (away : j≠g+28) : w.mem j=u.mem j := Function.update_of_ne away _ _
      have iw:=info.stable u w iu (fun j h=>keep j h.2.2.2.2.2.2)
      have st : State g v true w :=
        ⟨(keep 6 (by have := info.low;omega)).trans state.1,
          (keep _ (by omega)).trans state.2.1,(keep _ (by omega)).trans state.2.2.1,
          (keep _ (by omega)).trans state.2.2.2.1,by simp [w,NatState.put]⟩
      have valid : AbsoluteMajorityWindow.Valid keys v := ⟨non,by rw [size],[],rfl,fun _ _ _=>List.nil_prefix⟩
      obtain ⟨k,d,before,body,lo,cut,flag,final,di,doo,fd⟩:=drive info n v w valid (by simp [v,amount]) iw st
      have next : BEval R (.ifLt 0 (value 25) (.seq (NativeRopePrefix.put 28 1) (NativeCompactMajorityControl.loop back)) .skip) u
          (1+(1+k)) d := .yes ⟨zero,length.2⟩ (by rw [length.1];exact non) (.seq put body)
      have price := Nat.mul_le_mul_left (allowance+6) ticks
      change k ≤ visitCost pieces parts*n+(allowance+6)*r.2+1 at before
      refine ⟨4+(1+(1+k)),d,?_,.seq first next,lo,cut,flag,?_,?_,final,di.trans ui,doo.trans uo,?_⟩
      · change 4+(1+(1+k))≤7+visitCost pieces parts*n+(allowance+6)*(n*(1+2*Nat.clog 2 (n+1)))
        omega
      · rw [lo,cut]
        exact result
      · rw [lo]
        exact rank
      · intro j h
        exact (fd j h).trans ((keep j h.2.2.2.2.2.2).trans (frameU j h))
    · have empty : n=0 := by omega
      have done : r=((0,0),0) := by
        change CompactMajorityReference.find keys n ⟨0,n,0⟩=((0,0),0)
        rw [empty]
        rfl
      have next : BEval R (.ifLt 0 (value 25) (.seq (NativeRopePrefix.put 28 1) (NativeCompactMajorityControl.loop back)) .skip) u 1 u :=
        .no ⟨zero,length.2⟩ (by rw [length.1,empty];exact le_rfl) (.skip _)
      refine ⟨5,u,by unfold work;omega,.seq first next,?_,?_,state.2.2.2.2,?_,?_,iu,ui,uo,frameU⟩
      · rw [done];exact state.2.1
      · rw [done];exact state.2.2.2.1
      · have row : u.mem (g+20)=0 := state.2.1
        have len : u.mem (g+22)=0 := state.2.2.2.1
        rw [row,len]
        simpa [done] using result
      · omega
  · intro back
    have stage := native_execute_compact_majority_step.2 back
    have first : NativeCompactMajorityControl.init.room := by
      dsimp [NativeCompactMajorityControl.init,cmds,NativeRopePrefix.put,slot,value,Cmd.room,Expr.need]
      decide
    have loopOk : (NativeCompactMajorityControl.loop back).room := by
      exact ⟨⟨by decide,by decide⟩,stage⟩
    exact ⟨first,⟨by decide,by decide⟩,⟨⟨by decide,by decide⟩,loopOk⟩,True.intro⟩
