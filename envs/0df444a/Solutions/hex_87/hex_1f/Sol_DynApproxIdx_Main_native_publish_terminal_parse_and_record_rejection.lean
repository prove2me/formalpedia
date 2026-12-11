-- Prove2me | solution 1 for DynApproxIdx.Main.native_publish_terminal_parse_and_record_rejection
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T22:59:29.294281+00:00
-- url     : https://prove2.me/submissions/b065ee10-afeb-4f90-8036-05a5ac4832af

import Definitions.hex_10.hex_f2.Def_DynApproxIdx_Main_NativePublishTerminalParse
import Theorems.hex_a3.hex_d6.Thm_DynApproxIdx_Main_native_record_sticky_sample_rejection

open DynApproxIdx.Main DynApproxIdx.Main.NativePublishTerminalParse DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.FixedScaleController (header setAll)
open DynApproxIdx.Main.DirectoryParseRepair (removeCell lengthCell arrayCell loadWord)
open DynApproxIdx.Main.NativeRejectedHardQuery (flagCell)
set_option maxHeartbeats 1500000

private theorem keep (s : NatState) (a v j : ℕ) (no : j≠a) : (s.put a v).mem j=s.mem j := by
  simp [NatState.put,Function.update_of_ne no]
private theorem assign {R r v : ℕ} {s : NatState} {e : Expr} (fit : e.small R s.mem) (eq : e.eval s.mem=v) :
    BEval R (.set r e) s 1 (s.put r v) := by subst v;exact .set fit
private theorem smallReg {R r : ℕ} {u : NatState} (idx : r < 64) (fit : u.mem r < R) :
    (reg r).small R u.mem := ⟨Or.inl idx,fit⟩
private theorem loadCell {R r v : ℕ} {u : NatState} (lo : 128 ≤ r) (fit : r < R) (fits : v < R) (atR : u.mem r=v) :
    (loadWord r).small R u.mem := ⟨fit,Or.inr lo,atR.symm ▸ fits⟩
private theorem oldCount {R : ℕ} {s : NatState} (x : List ℕ) (cap : 160 < R)
    (given : s.mem terminal=codeOf x) (small : codeOf x < R) (one : x.length ≤ 1) :
    ∃ (c : ℕ) (u : NatState),c ≤ 3 ∧ BEval R oldLength s c u ∧ u.mem 38=x.length ∧ u.input=s.input ∧ u.output=s.output ∧
      ∀j,j≠38 → u.mem j=s.mem j := by
  let t:=s.put 38 0
  have zero : BEval R (.set 38 0) s 1 t := .set (by change 0 < R;omega)
  have old := (keep s 38 0 terminal (by decide)).trans given
  have lenWord : (loadWord terminal).small R t.mem :=
    loadCell (by decide) (by change 134 < R;omega) small old
  have cond : (0 : Expr).small R t.mem ∧ (loadWord terminal).small R t.mem :=
    ⟨by change 0 < R;omega,lenWord⟩
  cases x with
  | nil =>
    have h : (loadWord terminal).eval t.mem≤(0 : Expr).eval t.mem := by change t.mem terminal ≤ 0;rw [old];decide
    exact ⟨2,t,by decide,.seq zero (.no cond h (.skip _)),by simp [t,NatState.put],rfl,rfl,keep s 38 0⟩
  | cons a xs =>
    have h : (0 : Expr).eval t.mem < (loadWord terminal).eval t.mem := by
      change 0 < t.mem terminal
      rw [old]
      change 0 < a+1
      omega
    let u:=t.put 38 1
    have body : BEval R (.set 38 1) t 1 u := .set (by change 1 < R;omega)
    exact ⟨3,u,le_rfl,.seq zero (.yes cond h body),by simp [u,NatState.put];simpa using one,rfl,rfl,
      fun j no=>(keep t 38 1 j no).trans (keep s 38 0 j no)⟩

private theorem measureAfter {R start source} {before removed added after : List ℕ} {s : NatState}
    (ready : Input R start source before removed added after s) :
    ∃ (c : ℕ) (u : NatState),c ≤ 6 ∧ BEval R NativePublishTerminalParse.measure s c u ∧ u.mem 38=after.length ∧ u.mem 40=added.length ∧
      after.length < R ∧ u.input=s.input ∧ u.output=s.output ∧ ∀j,j≠38 → j≠39 → j≠40 → u.mem j=s.mem j := by
  obtain ⟨cap,_,_,beforeFit,addedFit,_⟩:=ready.fits
  obtain ⟨l,r,_,old,new⟩:=ready.splice
  have removedFit : removed.length < R := by have bounds:=ready.size;rw [old] at bounds;simp at bounds;omega
  have size : before.length-removed.length+added.length=after.length := by rw [old,new];simp;omega
  have afterFit : after.length < R := by have bound:=ready.size;omega
  obtain ⟨a,t,aFit,first,n,ti,to',tHeap⟩:=oldCount before cap ready.oldCode beforeFit ready.size
  let u:=t.put 39 removed.length
  let v:=u.put 40 added.length
  let d:=v.put 38 after.length
  have datRemoved := (tHeap removeCell (by decide)).trans ready.cuts.1
  have datAdded := (keep t 39 removed.length lengthCell (by decide)).trans ((tHeap lengthCell (by decide)).trans ready.cuts.2)
  have firstLoad : BEval R (.set 39 (loadWord removeCell)) t 1 u :=
    assign (loadCell (by decide) (by change 146 < R;omega) removedFit datRemoved) datRemoved
  have secondLoad : BEval R (.set 40 (loadWord lengthCell)) u 1 v :=
    assign (loadCell (by decide) (by change 148 < R;omega) (by omega) datAdded) datAdded
  have at38 : v.mem 38=before.length := (keep u 40 added.length 38 (by decide)).trans ((keep t 39 removed.length 38 (by decide)).trans n)
  have at39 : v.mem 39=removed.length := (keep u 40 added.length 39 (by decide)).trans (by simp [u,NatState.put])
  have at40 : v.mem 40=added.length := by simp [v,NatState.put]
  have third : BEval R (.set 38 (reg 38-reg 39+reg 40)) v 1 d :=
    assign ⟨⟨smallReg (by decide) (at38.symm ▸ (by have := ready.size;omega)),smallReg (by decide) (at39.symm ▸ removedFit)⟩,
      smallReg (by decide) (at40.symm ▸ (by omega))⟩ (by change v.mem 38-v.mem 39+v.mem 40=after.length;rw [at38,at39,at40,size])
  refine ⟨a+3,d,by omega,.seq first (.seq firstLoad (.seq secondLoad (.seq third (.skip _)))),
    by simp [d,NatState.put],(keep v 38 after.length 40 (by decide)).trans at40,afterFit,ti,to',?_⟩
  intro j no38 no39 no40
  exact (keep v 38 after.length j no38).trans ((keep u 40 added.length j no40).trans
    ((keep t 39 removed.length j no39).trans (tHeap j no38)))

private theorem commit {R source : ℕ} {before added after : List ℕ} {s : NatState}
    (cap : 160 < R) (old : s.mem terminal=codeOf before) (sized : s.mem 38=after.length)
    (fresh : s.mem 40=added.length) (afterFit : after.length < R) (addedFit : added.length < R)
    (srcLo : 128 ≤ source) (srcHi : source < R) (src : s.mem arrayCell=source)
    (payload : ∀v,added.head?=some v → s.mem source=v) (codes : ∀v∈added,v+1 < R)
    (remain : added=[] → after.length=1 → after=before) (head : added≠[] → after.length=1 → after=added) :
    ∃ (cost : ℕ) (d : NatState),cost ≤ 4 ∧ BEval R NativePublishTerminalParse.publish s cost d ∧
      (after.length ≤ 1 → d.mem terminal=codeOf after) ∧ d.input=s.input ∧ d.output=s.output ∧ ∀j,j≠terminal → d.mem j=s.mem j := by
  have pop : (reg 38).small R s.mem := smallReg (by decide) (sized.symm ▸ afterFit)
  have shape : (reg 38).small R s.mem ∧ (2 : Expr).small R s.mem := ⟨pop,by change 2 < R;omega⟩
  by_cases overflowing : 1 < after.length
  · have no : (2 : Expr).eval s.mem≤(reg 38).eval s.mem := by change 2 ≤ s.mem 38;omega
    exact ⟨1,s,by decide,.no shape no (.skip _),fun h=>by omega,rfl,rfl,fun _ _=>rfl⟩
  · have yes : (reg 38).eval s.mem < (2 : Expr).eval s.mem := by change s.mem 38 < 2;omega
    have shape1 : (reg 38).small R s.mem ∧ (1 : Expr).small R s.mem := ⟨pop,by change 1 < R;omega⟩
    by_cases empty : after.length=0
    · let d:=s.put terminal 0
      have cmd : BEval R writeEmpty s 1 d := .store (by change 134 < R;omega) (Or.inr (by change 128 ≤ terminal;decide)) (by change 0 < R;omega)
      have verdict : (reg 38).eval s.mem < (1 : Expr).eval s.mem := by change s.mem 38 < 1;omega
      refine ⟨3,d,by decide,.yes shape yes (.yes shape1 verdict cmd),fun _=>?_,rfl,rfl,keep s terminal 0⟩
      have nil := List.length_eq_zero_iff.mp empty
      simp [nil,d,codeOf,NatState.put]
    · have length : after.length=1 := by omega
      have verdict : (1 : Expr).eval s.mem ≤ (reg 38).eval s.mem := by change 1 ≤ s.mem 38;omega
      have shape0 : (0 : Expr).small R s.mem ∧ (reg 40).small R s.mem :=
        ⟨by change 0 < R;omega,smallReg (by decide) (fresh.symm ▸ addedFit)⟩
      cases addEq : added with
      | nil =>
        have no : (reg 40).eval s.mem ≤ (0 : Expr).eval s.mem := by change s.mem 40 ≤ 0;rw [fresh,addEq];rfl
        exact ⟨3,s,by decide,.yes shape yes (.no shape1 verdict (.no shape0 no (.skip _))),
          fun _=>(remain addEq length).symm ▸ old,rfl,rfl,fun _ _=>rfl⟩
      | cons x xs =>
        let d:=s.put terminal (x+1)
        have lookup : s.mem source=x := payload _ (by rw [addEq];rfl)
        have fit : x+1 < R := codes _ (by rw [addEq];simp)
        have readAddr : (loadWord arrayCell).small R s.mem :=
          loadCell (by decide) (by change 147 < R;omega) srcHi src
        have evalAddr : (loadWord arrayCell).eval s.mem=source := src
        have readCode : (.load (loadWord arrayCell) : Expr).small R s.mem := by
          refine ⟨readAddr,?_⟩
          rw [evalAddr,lookup]
          exact ⟨Or.inr srcLo,by omega⟩
        have cmd : BEval R writeSingleton s 1 d := by
          have eq : ((.load (loadWord arrayCell) : Expr)+1).eval s.mem=x+1 := by change s.mem ((loadWord arrayCell).eval s.mem)+1=x+1;rw [evalAddr,lookup]
          change BEval R (.store (.lit terminal) _) s 1 (s.put terminal (x+1))
          rw [←eq]
          exact .store (by change 134 < R;omega) (Or.inr (by change 128 ≤ terminal;decide)) ⟨readCode,by change 1 < R;omega⟩
        have yesA : (0 : Expr).eval s.mem < (reg 40).eval s.mem := by change 0 < s.mem 40;rw [fresh,addEq];simp
        have data : after=x::xs := (head (by rw [addEq];simp) length).trans addEq
        refine ⟨4,d,le_rfl,.yes shape yes (.no shape1 verdict (.yes shape0 yesA cmd)),
          fun _=>by simp [d,NatState.put,data,codeOf],rfl,rfl,keep s terminal (x+1)⟩

theorem solution : NativePublishTerminalParse.Spec := by
  constructor
  · intro R start source before removed added after s ready
    obtain ⟨cap,srcLo,srcHi,_,addedFit,codes⟩:=ready.fits
    obtain ⟨a,u,ab,scanned,n,m,nFit,ui,uo,heapU⟩:=measureAfter ready
    have flagFit : flagCell < R := by change 140 < R;omega
    obtain ⟨b,v,bb,check,sticky,vi,vo,heapV⟩:=native_record_sticky_sample_rejection.1 R 38 after.length false u
      (by decide) flagFit nFit n ((heapU _ (by decide) (by decide) (by decide)).trans ready.fresh)
    have measured : v.mem 38=after.length := (heapV _ (by decide)).trans n
    have addedLen : v.mem 40=added.length := (heapV _ (by decide)).trans m
    have oldTerm : v.mem terminal=codeOf before := (heapV _ (by decide)).trans ((heapU _ (by decide) (by decide) (by decide)).trans ready.oldCode)
    have src : v.mem arrayCell=source := (heapV _ (by decide)).trans ((heapU _ (by decide) (by decide) (by decide)).trans ready.payload.1)
    have sourceData (x : ℕ) (hx : added.head?=some x) : v.mem source=x :=
      (heapV _ (by change source≠140;omega)).trans
        ((heapU _ (by omega) (by omega) (by omega)).trans (ready.payload.2 _ hx))
    have unchanged : added=[] → after.length=1 → after=before := by
      intro nil len
      obtain ⟨l,r,_,old,new⟩:=ready.splice
      have size := ready.size
      have no : removed=[] := by rw [old] at size;rw [new,nil] at len;simp at size len;apply List.length_eq_zero_iff.mp;omega
      rw [new,old,no,nil]
    have singleton : added≠[] → after.length=1 → after=added := by
      intro nonempty len
      obtain ⟨l,r,_,_,new⟩:=ready.splice
      have apos : 0 < added.length := List.length_pos_iff.mpr nonempty
      have lNil : l=[] := by rw [new] at len;simp at len;apply List.length_eq_zero_iff.mp;omega
      have rNil : r=[] := by rw [new] at len;simp at len;apply List.length_eq_zero_iff.mp;omega
      simp [new,lNil,rNil]
    obtain ⟨c,d,cb,final,data,di,doo,heapD⟩:=commit cap oldTerm measured addedLen nFit (by omega) (by omega) srcHi
      src sourceData codes unchanged singleton
    refine ⟨a+(b+c),d,by omega,.seq scanned (.seq check final),(heapD _ (by decide)).trans measured,?_,data,
      di.trans (vi.trans ui),doo.trans (vo.trans uo),?_⟩
    · rw [heapD _ (by decide),sticky]
      simp [NativeStickyRejection.state]
    · intro j no
      have h : j≠38 ∧ j≠39 ∧ j≠40 ∧ j≠flagCell ∧ j≠terminal := by simpa using no
      exact (heapD _ h.2.2.2.2).trans ((heapV _ h.2.2.2.1).trans (heapU _ h.1 h.2.1 h.2.2.1))
  · exact ⟨by dsimp [NativePublishTerminalParse.measure,oldLength,setAll,loadWord,Cmd.room,Expr.need];decide,
      native_record_sticky_sample_rejection.2.2 38 (by decide),
      by dsimp [NativePublishTerminalParse.publish,writeEmpty,NativePublishTerminalParse.singleton,writeSingleton,loadWord,Cmd.room,Expr.need];decide⟩
