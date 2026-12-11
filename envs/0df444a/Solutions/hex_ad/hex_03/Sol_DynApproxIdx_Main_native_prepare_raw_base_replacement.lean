-- Prove2me | solution 1 for DynApproxIdx.Main.native_prepare_raw_base_replacement
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T22:52:47.449645+00:00
-- url     : https://prove2.me/submissions/f0fccf9d-c48b-455b-8335-981e0a2b1e54

import Definitions.hex_45.hex_8d.Def_DynApproxIdx_Main_NativeRawBaseReplacement
import Theorems.hex_35.hex_3b.Thm_DynApproxIdx_Main_native_signature_record_build

open DynApproxIdx.Main DynApproxIdx.Main.NativeRawBaseReplacement DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.SignatureArena (Built Bin leafCmd optionPlaced)
open DynApproxIdx.Main.NativeLetterIngress (Edit)
open DynApproxIdx.Main.NativeRawBaseEditMeaning (replacement)
open DynApproxIdx.Main.NativeOrderedLookup (parts below)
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



private theorem config {R top root i old : ℕ} (s : NatState)
    (floor : 160 < top) (topFit : top < R) (rootFit : root < R) (iFit : i < R) (oldFit : old < R)
    (atTop : s.mem 136=top) (atRoot : s.mem 160=root) (atI : s.mem 45=i) (atOld : s.mem 60=old) :
    ∃d,BEval R configure s 4 d ∧ d.mem 6=top ∧ d.mem 50=root ∧ d.mem 52=i ∧ d.mem 53=old ∧ d.input=s.input ∧ d.output=s.output ∧
      ∀j,j≠6 → j≠50 → j≠52 → j≠53 → d.mem j=s.mem j := by
  let a:=s.put 6 top
  let b:=a.put 50 root
  let c:=b.put 52 i
  let d:=c.put 53 old
  have one : BEval R (.set 6 (.load 136)) s 1 a :=
    putValue (readVal (e:=136) (addr:=136) ⟨rfl,by change 136<R;omega⟩ (by decide) atTop topFit)
  have two : BEval R (.set 50 (.load 160)) a 1 b :=
    putValue (readVal (e:=160) (addr:=160) ⟨rfl,by change 160<R;omega⟩ (by decide)
      (by simpa [a,NatState.put] using atRoot) rootFit)
  have three : BEval R (.set 52 (reg 45)) b 1 c :=
    putValue (regVal b 45 _ (by decide) (by simpa [a,b,NatState.put] using atI) iFit)
  have four : BEval R (.set 53 (reg 60)) c 1 d :=
    putValue (regVal c 60 _ (by decide) (by simpa [a,b,c,NatState.put] using atOld) oldFit)
  refine ⟨d,.seq one (.seq two (.seq three (.seq four (.skip _)))),by simp [d,c,b,a,NatState.put],
    by simp [d,c,b,NatState.put],by simp [d,c,NatState.put],by simp [d,NatState.put],rfl,rfl,?_⟩
  intro j n6 n50 n52 n53
  simp [d,c,b,a,NatState.put,Function.update_of_ne n6,Function.update_of_ne n50,Function.update_of_ne n52,Function.update_of_ne n53]

private theorem buildLeaf {R B top a id : ℕ} (s : NatState) (low : 128 ≤ top) (fit : top+13<R)
    (iFit : id+1<R) (bFit : B<R) (bLo : 0<B) (aFit : a<B)
    (cursor : s.mem 6=top) (letter : s.mem 46=a) (name : s.mem 56=id) :
    ∃d,BEval R atLeaf s 19 d ∧ d.mem 51=top ∧ d.mem 6=top+13 ∧ optionPlaced B R (top+13) d 51 (replacement (.insertion a) id) ∧
      d.input=s.input ∧ d.output=s.output ∧
      ∀j,(j<7 ∨ 10<j) → j≠6 → j≠51 → (j<top ∨ top+13≤j) → d.mem j=s.mem j := by
  let x:=s.put 7 0
  let y:=x.put 8 a
  let z:=y.put 9 0
  let u:=z.put 10 id
  have one : BEval R (.set 7 0) s 1 x := .set (by change 0<R;omega)
  have two : BEval R (.set 8 (reg 46)) x 1 y :=
    putValue (regVal x 46 _ (by decide) (by simpa [x,NatState.put] using letter) (by omega))
  have three : BEval R (.set 9 0) y 1 z := .set (by change 0<R;omega)
  have four : BEval R (.set 10 (reg 56)) z 1 u :=
    putValue (regVal z 56 _ (by decide) (by simpa [x,y,z,NatState.put] using name) (by omega))
  have prep : BEval R leafArgs s 4 u := .seq one (.seq two (.seq three (.seq four (.skip _))))
  have u6 : u.mem 6=top := by simpa [u,z,y,x,NatState.put] using cursor
  obtain ⟨v,leaf,vi,vo,placed,heapV⟩:=(native_signature_record_build R B top u).1 (.letter a) id low fit iFit bFit
    (by simpa [below,parts] using show 0<B ∧ a<B ∧ 0<B from ⟨bLo,aFit,bLo⟩) u6
    (by simp [u,z,y,x,NatState.put,parts]) (by simp [u,z,y,NatState.put,parts]) (by simp [u,z,NatState.put,parts])
    (by simp [u,NatState.put])
  have vTop : v.mem 6=top := (heapV _ (Or.inl (by omega))).trans u6
  let w:=v.put 51 top
  let d:=w.put 6 (top+13)
  have push : BEval R (.set 51 (reg 6)) v 1 w := putValue (regVal v 6 _ (by decide) vTop (by omega))
  have six : w.mem 6=top := by simpa [w,NatState.put] using vTop
  have endAt : BEval R (.set 6 (reg 6+13)) w 1 d :=
    putValue (addVal (regVal w 6 _ (by decide) six (by omega)) ⟨rfl,by change 13<R;omega⟩)
  have high (j : ℕ) (lo : 128 ≤ j) : d.mem j=v.mem j := by
    simp [d,w,NatState.put,Function.update_of_ne (by omega : j≠6),Function.update_of_ne (by omega : j≠51)]
  refine ⟨d,.seq prep (.seq leaf (.seq push endAt)),by simp [d,w,NatState.put],by simp [d,NatState.put],?_,vi,vo,?_⟩
  · have dPtr : d.mem 51=top := by simp [d,w,NatState.put]
    change SignatureArena.placed B R (top+13) d.mem (d.mem 51) (.tip (.letter a) id)
    rw [dPtr]
    obtain ⟨lo,cap,words,fields⟩:=placed
    refine ⟨lo,cap,?_,fields⟩
    intro j
    rw [high (top+j) (by omega),high (top+5) (by omega),high (top+6) (by omega)]
    exact words j
  · intro j lowDiff n6 n51 no
    have clear (k : ℕ) (left : 7≤k) (right : k≤10) : j≠k := by omega
    exact (by simp [d,w,NatState.put,Function.update_of_ne n6,Function.update_of_ne n51] : d.mem j=v.mem j).trans
      ((heapV j no).trans (by simp [u,z,y,x,NatState.put,Function.update_of_ne (clear 7 (by decide) (by decide)),
        Function.update_of_ne (clear 8 (by decide) (by decide)),Function.update_of_ne (clear 9 (by decide) (by decide)),
        Function.update_of_ne (clear 10 (by decide) (by decide))]))

theorem solution : NativeRawBaseReplacement.Spec := by
  constructor
  · intro R B top root i id e s ready
    obtain ⟨low,fit,bFit,rootFit,iFit,idFit⟩:=ready.limits
    obtain ⟨cursor,rootAt,atI,name,old,new⟩:=ready.data
    have oldFit : e.oldLength<R := by cases e <;> simp [Edit.oldLength] <;> omega
    obtain ⟨u,start,topU,rootU,u52,u53,ui,uo,heapU⟩:=config (R:=R) s low (by omega) rootFit iFit oldFit cursor rootAt atI old
    have held (j : ℕ) (lo : 128 ≤ j) : u.mem j=s.mem j := heapU j (by omega) (by omega) (by omega) (by omega)
    have countU := (heapU 61 (by decide) (by decide) (by decide) (by decide)).trans new
    cases e with
    | deletion =>
      have t61 : u.mem 61=0 := countU
      let d:=u.put 51 0
      have empty : BEval R (.set 51 0) u 1 d := .set (by change 0<R;omega)
      have guard : (0 : Expr).small R u.mem ∧ (reg 61).small R u.mem :=
        ⟨by change 0<R;omega,Or.inl (by decide),t61.symm ▸ (by omega : 0<R)⟩
      have no : (reg 61).eval u.mem ≤ (0 : Expr).eval u.mem := by change u.mem 61 ≤ 0;rw [t61]
      exact ⟨6,d,by decide,.seq start (.no guard no empty),by simpa [d,used,Edit.newLength,NatState.put] using topU,
        by simpa [d,NatState.put] using rootU,by simpa [d,NatState.put] using u52,by simpa [d,NatState.put] using u53,
        by simp [Edit.newLength,d,NatState.put],by simp [optionPlaced,replacement,d,NatState.put],ui,uo,
        fun j lo _=>(by simp [d,NatState.put,Function.update_of_ne (by omega : j≠51)] : d.mem j=u.mem j).trans (held j lo)⟩
    | insertion a =>
      obtain ⟨atLetter,bLo,aFit⟩:=ready.letter
      have bound : top+13<R := fit
      have letterU := (heapU 46 (by decide) (by decide) (by decide) (by decide)).trans atLetter
      have nameU := (heapU 56 (by decide) (by decide) (by decide) (by decide)).trans name
      obtain ⟨d,build,d51,d6,layout,di,doo,heapD⟩:=buildLeaf (R:=R) u (by omega) bound idFit bFit bLo aFit topU letterU nameU
      have t61 : u.mem 61=1 := countU
      have guard : (0 : Expr).small R u.mem ∧ (reg 61).small R u.mem :=
        ⟨by change 0<R;omega,Or.inl (by decide),t61.symm ▸ (by omega : 1<R)⟩
      have yes : (0 : Expr).eval u.mem < (reg 61).eval u.mem := by change 0 < u.mem 61;rw [t61];decide
      exact ⟨24,d,le_rfl,.seq start (.yes guard yes build),d6,
        (heapD 50 (by decide) (by decide) (by decide) (Or.inl (by omega))).trans rootU,
        (heapD 52 (by decide) (by decide) (by decide) (Or.inl (by omega))).trans u52,
        (heapD 53 (by decide) (by decide) (by decide) (Or.inl (by omega))).trans u53,
        by simpa [Edit.newLength] using d51,layout,di.trans ui,doo.trans uo,fun j lo off=>(heapD j (by omega) (by omega) (by omega) off).trans (held j lo)⟩
  · dsimp [program,configure,atLeaf,leafArgs,leafCmd,SignatureArena.leafFields,SignatureArena.emitFields,
      SignatureArena.pointer,installLeaf,cmds,Cmd.room,Expr.need]
    decide
