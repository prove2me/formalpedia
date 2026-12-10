-- Prove2me | solution 1 for DynApproxIdx.Main.native_append_catalog_slice_windows
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T17:38:35.314392+00:00
-- url     : https://prove2.me/submissions/ebfacbb8-28f3-42d3-9cd1-7e9f92eb3c37

import Definitions.hex_5f.hex_06.Def_DynApproxIdx_Main_NativeCatalogSliceBatch
import Theorems.hex_ce.hex_da.Thm_DynApproxIdx_Main_native_materialize_catalog_slice_window

open DynApproxIdx.Main DynApproxIdx.Main.NativeCatalogSliceBatch DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.NativeCatalogSlice (Slice words)
open DynApproxIdx.Main.NativeCatalogSliceWindow (data window extent)
open DynApproxIdx.Main.NativeNumericFormation (wordsAt)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private def val (R : ℕ) (s : NatState) (e : Expr) (x : ℕ) : Prop :=
  e.eval s.mem=x ∧ e.small R s.mem
private theorem regVal {R} (s : NatState) (r v : ℕ) (small : r < 64) (eq : s.mem r=v) (fit : v < R) :
    val R s (reg r) v := ⟨eq,Or.inl small,eq ▸ fit⟩

private theorem putValue {R r e s v} (h : val R s e v) : BEval R (.set r e) s 1 (s.put r v) := by
  rw [←h.1]
  exact .set h.2



private theorem dataLength (xs : List Slice) : (data xs).length=6*xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [data,words] at ih ⊢
    omega

private theorem appendData (u v : List Slice) : data (u++v)=data u++data v := by simp [data,List.flatMap_append]

private theorem mergeOutput {dst : ℕ} {old add : List Slice} {s d : NatState}
    (prior : wordsAt s.mem dst (data old)) (new : wordsAt d.mem (dst+6*old.length) (data add))
    (prefixFrame : ∀j,j < dst+6*old.length → 128 ≤ j → d.mem j=s.mem j) (low : 128 ≤ dst) :
    wordsAt d.mem dst (data (old++add)) := by
  rw [appendData]
  intro j within
  by_cases before : j < (data old).length
  · have fit : j < 6*old.length := by simpa only [dataLength] using before
    rw [prefixFrame _ (by omega) (by omega)]
    have get : (data old++data add)[j]! = (data old)[j]! := by
      rw [getElem!_pos (data old++data add) j within,getElem!_pos (data old) j before,List.getElem_append_left before]
    rw [get]
    exact prior j before
  · have beyond : (data old).length ≤ j := by omega
    have tail : j-(data old).length < (data add).length := by simp at within;omega
    have eq : dst+6*old.length+(j-(data old).length)=dst+j := by rw [dataLength] at beyond ⊢;omega
    have read := new (j-(data old).length) tail
    rw [eq] at read
    have shape : (data old++data add)[j]! = (data add)[j-(data old).length]! := by
      rw [getElem!_pos (data old++data add) j within,getElem!_pos (data add) (j-(data old).length) tail,List.getElem_append_right beyond]
    exact read.trans shape.symm

private theorem taskLength (xs : List Task) : (taskData xs).length=4*xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [taskData,fields] at ih ⊢
    omega

private theorem dropTasks (xs : List Task) (i : ℕ) : (taskData xs).drop (4*i)=taskData (xs.drop i) := by
  induction i generalizing xs with
  | zero => simp
  | succ i ih =>
    cases xs with
    | nil => simp [taskData]
    | cons x xs =>
      change (fields x++taskData xs).drop (4*(i+1))=taskData (xs.drop i)
      rw [List.drop_append]
      have h : (fields x).length=4 := rfl
      rw [List.drop_eq_nil_of_le (by rw [h];omega),List.nil_append,h,show 4*(i+1)-4=4*i by omega,ih]

private theorem atHead {table : ℕ} {xs rest : List Task} {x : Task} (s : NatState) (i : ℕ)
    (tail : xs.drop i=x::rest) (atAll : wordsAt s.mem table (taskData xs)) :
    wordsAt s.mem (table+4*i) (fields x) := by
  intro j hj
  have sub : (taskData xs).drop (4*i)=fields x++taskData rest := by rw [dropTasks,tail];rfl
  have t : (taskData xs)[4*i+j]?=some (fields x)[j] := by
    have r := congrArg (fun z : List ℕ=>z[j]?) sub
    rw [List.getElem?_drop,List.getElem?_append_left hj,List.getElem?_eq_getElem hj] at r
    exact r
  have pos := (List.getElem?_eq_some_iff.mp t).choose
  have eval := (List.getElem?_eq_some_iff.mp t).choose_spec
  have h := atAll (4*i+j) pos
  rw [getElem!_pos (taskData xs) (4*i+j) pos,eval,←getElem!_pos (fields x) j hj] at h
  simpa [Nat.add_assoc] using h

private theorem highOutside {j : ℕ} (hj : 128 ≤ j) : j∉scratch := by
  simp [scratch,NativeCatalogSliceWindow.scratch]
  omega

private theorem copyLive {back R dst n s d x} (ok : Live back R dst n s x) (f : Frame dst n s d) :
    Live back R dst n d x := by
  refine ⟨ok.srcLo,ok.srcHi,ok.ends,ok.extentFit,ok.apart,?_,ok.slices⟩
  intro j p
  have h : j < 6*x.slices.length := by simpa only [dataLength] using p
  have dlo:=ok.srcLo
  have sep:=ok.apart
  exact (f _ (highOutside (by omega)) (by omega)).trans (ok.rows j p)

private theorem copyInput {back R table dst tasks s d} (ok : Input back R table dst tasks s)
    (f : Frame dst (capacity tasks) s d) : Input back R table dst tasks d := by
  have low:=ok.dstLo
  have tableLo:=ok.tableLo
  have apart:=ok.apart
  obtain ⟨a,b,c⟩:=ok.registers
  refine ⟨tableLo,ok.tableHi,low,ok.dstHi,apart,?_,fun t mem=>copyLive (ok.sources t mem) f,
    ⟨(f 8 (by decide) (Or.inl (by omega))).trans a,(f 9 (by decide) (Or.inl (by omega))).trans b,
      (f 10 (by decide) (Or.inl (by omega))).trans c⟩⟩
  intro j p
  have u : j < 4*tasks.length := by simpa only [taskLength] using p
  exact (f _ (highOutside (by omega)) (by omega)).trans (ok.tableRows j p)

private theorem fieldsFit {back R dst n s t} (ok : Live back R dst n s t) :
    ∀ q ∈ fields t,q < R := by
  have b:=ok.srcHi
  have f:=ok.ends.2
  simp only [fields,List.mem_cons,List.not_mem_nil,or_false]
  intro q h
  rcases h with rfl | rfl | rfl | rfl
  all_goals have := ok.ends.1; omega

private theorem readField {R table i : ℕ} (s : NatState) (t : Task) (k : ℕ) (kb : k < 4)
    (lo : 128 ≤ table) (hi : table+4*i+4 < R) (a : s.mem 8=table) (b : s.mem 11=i)
    (row : wordsAt s.mem (table+4*i) (fields t)) (fit : ∀q∈fields t,q<R) :
    val R s (field k) ((fields t)[k]!) := by
  have small : k < (fields t).length := kb
  have word := row k small
  have address : (reg 8+4*reg 11+(Expr.lit k)).eval s.mem=table+4*i+k := by
    change s.mem 8+4*s.mem 11+k=_
    rw [a,b]
  refine ⟨?_,?_,?_,?_⟩
  · exact (congrArg s.mem address).trans word
  · exact ⟨⟨(regVal s 8 table (by decide) a (by omega)).2,by change 4 < R;omega,
      (regVal s 11 i (by decide) b (by omega)).2⟩,by change k < R;omega⟩
  · rw [address]
    exact Or.inr (by omega)
  · rw [address,word,getElem!_pos (fields t) k small]
    exact fit _ (List.getElem_mem small)

private theorem setupRun {back : Bool} {R table dst n i out : ℕ} {s : NatState} {t : Task}
    (tableLo : 128 ≤ table) (tableHi : table+4*i+4 < R) (dstFit : dst+6*out < R)
    (a : s.mem 8=table) (b : s.mem 11=i) (c : s.mem 10=dst) (d : s.mem 12=out)
    (row : wordsAt s.mem (table+4*i) (fields t)) (live : Live back R dst n s t) :
    ∃ u,BEval R setup s 5 u ∧ u.mem 0=t.src ∧ u.mem 1=t.slices.length ∧ u.mem 2=t.lo ∧
      u.mem 3=t.hi ∧ u.mem 4=dst+6*out ∧ u.input=s.input ∧ u.output=s.output ∧
      ∀ j,5 ≤ j → u.mem j=s.mem j := by
  let u0:=s.put 0 t.src
  let u1:=u0.put 1 t.slices.length
  let u2:=u1.put 2 t.lo
  let u3:=u2.put 3 t.hi
  let u4:=u3.put 4 (dst+6*out)
  have read (z : NatState) (keep : ∀j,5 ≤ j → z.mem j=s.mem j) (k : ℕ) (kb : k < 4) :=
    readField z t k kb tableLo tableHi ((keep 8 (by decide)).trans a) ((keep 11 (by decide)).trans b)
      (fun j hj=>(keep _ (by omega)).trans (row j hj)) (fieldsFit live)
  have k0 : ∀ j,5 ≤ j → u0.mem j=s.mem j := by
    intro j h
    simp [u0,NatState.put,Function.update_of_ne (by omega : j≠0)]
  have k1 : ∀ j,5 ≤ j → u1.mem j=s.mem j := by
    intro j h
    simpa [u1,NatState.put,Function.update_of_ne (by omega : j≠1)] using k0 j h
  have k2 : ∀ j,5 ≤ j → u2.mem j=s.mem j := by
    intro j h
    simpa [u2,NatState.put,Function.update_of_ne (by omega : j≠2)] using k1 j h
  have k3 : ∀ j,5 ≤ j → u3.mem j=s.mem j := by
    intro j h
    simpa [u3,NatState.put,Function.update_of_ne (by omega : j≠3)] using k2 j h
  have first : BEval R (.set 0 (field 0)) s 1 u0 := putValue (read s (by simp) 0 (by decide))
  have second : BEval R (.set 1 (field 1)) u0 1 u1 := putValue (read u0 k0 1 (by decide))
  have third : BEval R (.set 2 (field 2)) u1 1 u2 := putValue (read u1 k1 2 (by decide))
  have fourth : BEval R (.set 3 (field 3)) u2 1 u3 := putValue (read u2 k2 3 (by decide))
  have tar : val R u3 (reg 10+6*reg 12) (dst+6*out) := by
    have e:=(k3 10 (by decide)).trans c
    have f:=(k3 12 (by decide)).trans d
    refine ⟨?_,(regVal u3 10 dst (by decide) e (by omega)).2,by change 6 < R;have := live.srcLo;have := live.srcHi;omega,
      (regVal u3 12 out (by decide) f (by omega)).2⟩
    change u3.mem 10+6*u3.mem 12=_
    rw [e,f]
  have fifth : BEval R (.set 4 (reg 10+6*reg 12)) u3 1 u4 := putValue tar
  refine ⟨u4,.seq first (.seq second (.seq third (.seq fourth (.seq fifth (.skip _))))),
    by simp [u4,u3,u2,u1,u0,NatState.put],by simp [u4,u3,u2,u1,NatState.put],
    by simp [u4,u3,u2,NatState.put],by simp [u4,u3,NatState.put],by simp [u4,NatState.put],rfl,rfl,?_⟩
  intro j h
  simpa [u4,NatState.put,Function.update_of_ne (by omega : j≠4)] using k3 j h

private theorem advanceRun {R i before added : ℕ} (s : NatState) (wide : 1 < R)
    (ib : i+1 < R) (ob : before+added < R) (ci : s.mem 11=i) (co : s.mem 12=before) (ca : s.mem 7=added) :
    ∃ d,BEval R advance s 2 d ∧ d.mem 11=i+1 ∧ d.mem 12=before+added ∧ d.input=s.input ∧ d.output=s.output ∧
      ∀ j,j≠11 → j≠12 → d.mem j=s.mem j := by
  let u:=s.put 12 (before+added)
  let d:=u.put 11 (i+1)
  have both : val R s (reg 12+reg 7) (before+added) := by
    refine ⟨?_,(regVal s 12 before (by decide) co (by omega)).2,(regVal s 7 added (by decide) ca (by omega)).2⟩
    change s.mem 12+s.mem 7=_
    rw [co,ca]
  have first : BEval R (.set 12 (reg 12+reg 7)) s 1 u := putValue both
  have cursor : val R u (reg 11+1) (i+1) := by
    refine ⟨?_,(regVal u 11 i (by decide) ci (by omega)).2,wide⟩
    change u.mem 11+1=i+1
    exact congrArg (·+1) ci
  have second : BEval R (incr 11) u 1 d := putValue cursor
  refine ⟨d,.seq first (.seq second (.skip _)),by simp [d,NatState.put],by simp [d,u,NatState.put],rfl,rfl,?_⟩
  intro j no na
  simp [d,u,NatState.put,Function.update_of_ne no,Function.update_of_ne na]

private theorem runStep {back : Bool} {R table dst n i out : ℕ} {s : NatState} {t : Task}
    (tableLo : 128 ≤ table) (tableHi : table+4*i+4 < R) (dstLo : 128 ≤ dst) (dstHi : dst+6*n < R)
    (room : out+t.slices.length ≤ n)
    (a : s.mem 8=table) (b : s.mem 11=i) (c : s.mem 10=dst) (d : s.mem 12=out)
    (row : wordsAt s.mem (table+4*i) (fields t)) (live : Live back R dst n s t) :
    let emit:=window back t.slices t.lo t.hi
    ∃ cost u,cost ≤ 15*t.slices.length+11 ∧ BEval R (step back) s cost u ∧
      wordsAt u.mem (dst+6*out) (data emit) ∧ u.mem 11=i+1 ∧ u.mem 12=out+emit.length ∧
      u.input=s.input ∧ u.output=s.output ∧ emit.length ≤ t.slices.length ∧
      Frame (dst+6*out) t.slices.length s u := by
  intro emit
  obtain ⟨p,prep,pa,pb,pc,pd,pe,ip,ot,preserve⟩:=
    setupRun tableLo tableHi (by omega : dst+6*out < R) a b c d row live
  have fit : NativeCatalogSliceWindow.Input back R t.src (dst+6*out) t.lo t.hi t.slices p := by
    have sep:=live.apart
    have slo:=live.srcLo
    refine ⟨slo,live.srcHi,by omega,by omega,by omega,live.ends,live.extentFit,?_,live.slices,pa,pb,pc,pd,pe⟩
    intro j h
    exact (preserve _ (by omega)).trans (live.rows j h)
  obtain ⟨j,q,jb,clipping,pop,count,qi,qo,keep⟩:=native_materialize_catalog_slice_window.2.1
    back R t.src (dst+6*out) t.lo t.hi t.slices p fit
  have lengthBound : emit.length ≤ t.slices.length :=
    (native_materialize_catalog_slice_window.1 back t.slices t.lo t.hi live.ends.1
      (fun x mem=>(live.slices x mem).1)).2.1
  have cursor : q.mem 11=i := (keep 11 (by decide) (Or.inl (by omega))).trans ((preserve 11 (by decide)).trans b)
  have before : q.mem 12=out := (keep 12 (by decide) (Or.inl (by omega))).trans ((preserve 12 (by decide)).trans d)
  obtain ⟨u,move,ui,uo,ii,oo,last⟩:=
    advanceRun (R:=R) (i:=i) (before:=out) (added:=emit.length) q (by omega) (by omega) (by omega) cursor before count
  refine ⟨5+(j+2),u,by omega,.seq prep (.seq clipping move),?_,ui,uo,ii.trans (qi.trans ip),
    oo.trans (qo.trans ot),lengthBound,?_⟩
  · intro j h
    exact (last _ (by omega) (by omega)).trans (pop j h)
  · intro k no scope
    have no11 : k≠11 := by rintro rfl;exact no (by decide)
    have no12 : k≠12 := by rintro rfl;exact no (by decide)
    have after : 5 ≤ k := by
      by_contra h
      interval_cases k <;> exact no (by decide)
    have other : k∉NativeCatalogSliceWindow.scratch := by
      intro yes
      exact no (Finset.mem_union.mpr (Or.inr yes))
    exact (last k no11 no12).trans ((keep k other scope).trans (preserve k after))

private theorem scan {back R table dst all} (pending : List Task) (past : List Slice) (i : ℕ) (s : NatState)
    (ready : Input back R table dst all s) (tail : all.drop i=pending)
    (left : i+pending.length=all.length) (budget : past.length+capacity pending ≤ capacity all)
    (cursor : s.mem 11=i) (written : s.mem 12=past.length) (placed : wordsAt s.mem dst (data past)) :
    let out:=past++result back pending
    ∃ (cost : ℕ) (d : NatState),cost ≤ 15*capacity pending+12*pending.length+1 ∧ BEval R (loop back) s cost d ∧
      wordsAt d.mem dst (data out) ∧ d.mem 12=out.length ∧ d.input=s.input ∧ d.output=s.output ∧
      Frame dst (capacity all) s d := by
  intro out
  have tib := ready.tableHi
  have dib := ready.dstHi
  induction pending generalizing past i s with
  | nil =>
    have eq : i=all.length := by simpa using left
    obtain ⟨_,cap,_⟩:=ready.registers
    have vi:=regVal (R:=R) s 11 i (by decide) cursor (by omega)
    have capVal:=regVal (R:=R) s 9 all.length (by decide) cap (by omega)
    have run : BEval R (loop back) s 1 s := .stop ⟨vi.2,capVal.2⟩ (by rw [vi.1,capVal.1,eq])
    exact ⟨1,s,by simp [capacity],run,by simpa [out,result] using placed,
      by simpa [out,result] using written,rfl,rfl,fun _ _ _=>rfl⟩
  | cons t rest ih =>
    have ilim : i < all.length := by simp at left;omega
    have head : t ∈ all := List.mem_of_mem_drop (l:=all) (i:=i) (by simp [tail])
    obtain ⟨rtable,cap,rdst⟩:=ready.registers
    have vi:=regVal (R:=R) s 11 i (by decide) cursor (by omega)
    have capVal:=regVal (R:=R) s 9 all.length (by decide) cap (by omega)
    have total : capacity (t::rest)=t.slices.length+capacity rest := rfl
    have row : wordsAt s.mem (table+4*i) (fields t) := atHead s i tail ready.tableRows
    let win:=window back t.slices t.lo t.hi
    obtain ⟨j,u,jb,body,emitted,ui,countU,ip,ot,shape,preserve⟩:=
      runStep ready.tableLo (by omega : table+4*i+4 < R) ready.dstLo dib (by omega) rtable cursor rdst written row (ready.sources t head)
    change win.length ≤ t.slices.length at shape
    have full : Frame dst (capacity all) s u :=
      fun z no rg=>preserve z no (by omega)
    have inputU := copyInput ready full
    have tailU : all.drop (i+1)=rest := by rw [←List.tail_drop,tail,List.tail_cons]
    have prior : wordsAt u.mem dst (data (past++win)) :=
      mergeOutput placed emitted (fun j low high=>preserve j (highOutside high) (Or.inl low)) ready.dstLo
    have nextCount : u.mem 12=(past++win).length := by simpa using countU
    have restBudget : (past++win).length+capacity rest ≤ capacity all := by rw [List.length_append];omega
    have lf : i+1+rest.length=all.length := by simp at left;omega
    obtain ⟨k,d,kb,restRun,allRows,countD,di,doo,fd⟩:=ih (past++win) (i+1) u inputU tailU lf restBudget ui nextCount prior
    have glue : out=past++win++result back rest := by
      change past++(win++result back rest)=_
      rw [List.append_assoc]
    rw [glue]
    refine ⟨1+j+k,d,?_,.more ⟨vi.2,capVal.2⟩ (by rw [vi.1,capVal.1];exact ilim) body restRun,
      allRows,countD,di.trans ip,doo.trans ot,fun z no rg=>(fd z no rg).trans (full z no rg)⟩
    rw [total,List.length_cons]
    omega

private theorem seed {R dst n : ℕ} (s : NatState) (pos : 0 < R) :
    ∃ d,BEval R init s 2 d ∧ d.mem 11=0 ∧ d.mem 12=0 ∧ d.input=s.input ∧ d.output=s.output ∧ Frame dst n s d := by
  let a:=s.put 11 0
  let d:=a.put 12 0
  have first : BEval R (.set 11 0) s 1 a := .set pos
  have second : BEval R (.set 12 0) a 1 d := .set pos
  refine ⟨d,.seq first (.seq second (.skip _)),by simp [d,a,NatState.put],by simp [d,NatState.put],rfl,rfl,?_⟩
  intro j no _
  have neq (r : ℕ) (mem : r∈scratch) : j≠r := fun eq=>no (eq ▸ mem)
  simp [d,a,NatState.put,Function.update_of_ne (neq 11 (by decide)),Function.update_of_ne (neq 12 (by decide))]

theorem solution : NativeCatalogSliceBatch.Physical := by
  constructor
  · intro back R table dst tasks s ready out
    obtain ⟨u,prep,cur,written,ip,ot,keep⟩:=seed (R:=R) (dst:=dst) (n:=capacity tasks) s (by have := ready.dstHi;omega)
    obtain ⟨j,d,jb,run,pop,count,di,doo,frame⟩:=scan tasks [] 0 u (copyInput ready keep) (by simp) (by simp)
      (by simp) cur written (by simp [wordsAt,data])
    refine ⟨2+j,d,by omega,.seq prep run,?_,?_,di.trans ip,doo.trans ot,fun k no rg=>(frame k no rg).trans (keep k no rg)⟩
    · simpa [out] using pop
    · simpa [out] using count
  · intro back
    have starting : init.room := by dsimp [init,cmds,Cmd.room,Expr.need];decide
    have loading : setup.room := by dsimp [setup,field,cmds,Cmd.room,Expr.need];decide
    have moving : advance.room := by dsimp [advance,incr,cmds,Cmd.room,Expr.need];decide
    exact ⟨starting,⟨⟨by decide,by decide⟩,loading,native_materialize_catalog_slice_window.2.2 back,moving⟩⟩
