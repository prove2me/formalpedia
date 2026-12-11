-- Prove2me | solution 1 for DynApproxIdx.Main.native_commit_errata_payload_bucket
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T20:40:12.827572+00:00
-- url     : https://prove2.me/submissions/e5858e38-c3ff-4015-87a7-4cbe8911508a

import Definitions.hex_95.hex_28.Def_DynApproxIdx_Main_NativeErrataPayloadCommit
import Theorems.hex_f2.hex_0e.Thm_DynApproxIdx_Main_native_save_and_restore_errata_call_frame

open DynApproxIdx.Main DynApproxIdx.Main.NativeErrataPayloadCommit DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.NativeNumericFormation (wordsAt)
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

private theorem literal {R k : ℕ} (s : NatState) (p : k < R) : val R s (Expr.lit k) k := ⟨rfl,p⟩

private theorem storeValue {R addr arg s index value} (a : val R s addr index) (b : val R s arg value)
    (low : 128 ≤ index) : BEval R (.store addr arg) s 1 (s.put index value) := by
  rw [←a.1,←b.1]
  exact .store a.2 (Or.inr (a.1 ▸ low)) b.2

private theorem writeFields {R frame table i key dest old width : ℕ} (s : NatState)
    (floor : 128 ≤ frame) (room : frame+24 < R) (loTable : 128 ≤ table) (hiTable : record table i+3 < R)
    (apart : record table i+3 ≤ frame ∨ frame+24 ≤ record table i)
    (tagFit : key < R) (destFit : dest < R) (widthFit : old+width < R) (frameS : s.mem 63=frame)
    (t : s.mem 56=table) (atIndex : s.mem 57=i) (k : s.mem 58=key)
    (l : s.mem 52=dest) (before : s.mem 55=old) (after : s.mem 50=width) :
    ∃ d,BEval R publish s 5 d ∧ wordsAt d.mem (record table i) [key,dest,width] ∧
      d.mem (frame+20)=old+width ∧ d.mem 63=frame ∧ d.input=s.input ∧ d.output=s.output ∧
      ∀ j,128 ≤ j → j≠frame+20 → (j < record table i ∨ record table i+3 ≤ j) → d.mem j=s.mem j := by
  let p:=record table i
  have pLow : 128 ≤ p := by unfold p record;omega
  have pFit : p+3 < R := hiTable
  have iFit : i < R := by unfold record at hiTable;omega
  let a:=s.put 59 p
  let b:=a.put p key
  let c:=b.put (p+1) dest
  let e:=c.put (p+2) width
  let d:=e.put (frame+20) (old+width)
  have ar (j : ℕ) (h : j≠59) : a.mem j=s.mem j := by simp [a,NatState.put,Function.update_of_ne h]
  have br (j : ℕ) (h : j < 128) : b.mem j=a.mem j := by simp [b,NatState.put,Function.update_of_ne (by omega : j≠p)]
  have cr (j : ℕ) (h : j < 128) : c.mem j=b.mem j := by simp [c,NatState.put,Function.update_of_ne (by omega : j≠p+1)]
  have er (j : ℕ) (h : j < 128) : e.mem j=c.mem j := by simp [e,NatState.put,Function.update_of_ne (by omega : j≠p+2)]
  have first : BEval R (.set 59 (reg 56+3*reg 57)) s 1 a :=
    putValue (addVal (regVal s 56 _ (by decide) t (by unfold record at hiTable;omega))
      (mulVal (⟨rfl,by change 3 < R;omega⟩ : val R s 3 3) (regVal s 57 _ (by decide) atIndex iFit)))
  have ptr : a.mem 59=p := by simp [a,NatState.put]
  have second : BEval R (.store (reg 59) (reg 58)) a 1 b :=
    storeValue (regVal a 59 _ (by decide) ptr (by omega)) (regVal a 58 _ (by decide) ((ar _ (by decide)).trans k) tagFit) pLow
  have third : BEval R (.store (reg 59+1) (reg 52)) b 1 c :=
    storeValue (addVal (regVal b 59 _ (by decide) ((br _ (by decide)).trans ptr) (by omega)) (literal b (by omega : 1 < R)))
      (regVal b 52 _ (by decide) ((br _ (by decide)).trans ((ar _ (by decide)).trans l)) destFit) (by omega)
  have fourth : BEval R (.store (reg 59+2) (reg 50)) c 1 e :=
    storeValue (addVal (regVal c 59 _ (by decide) ((cr _ (by decide)).trans ((br _ (by decide)).trans ptr)) (by omega))
        (literal c (by omega : 2 < R)))
      (regVal c 50 _ (by decide) ((cr _ (by decide)).trans ((br _ (by decide)).trans ((ar _ (by decide)).trans after))) (by omega))
      (by omega)
  have erHold (j : ℕ) (lo : j < 128) (neq : j≠59) : e.mem j=s.mem j :=
    (er j lo).trans ((cr j lo).trans ((br j lo).trans (ar j neq)))
  have last : BEval R (.store (NativeErrataCallFrame.address 20) (reg 55+reg 50)) e 1 d :=
    storeValue (addVal (regVal e 63 _ (by decide) ((erHold _ (by decide) (by decide)).trans frameS) (by omega))
        (literal e (by omega : 20 < R)))
      (addVal (regVal e 55 _ (by decide) ((erHold _ (by decide) (by decide)).trans before) (by omega))
        (regVal e 50 _ (by decide) ((erHold _ (by decide) (by decide)).trans after) (by omega))) (by omega)
  refine ⟨d,.seq first (.seq second (.seq third (.seq fourth (.seq last (.skip _))))),?_,by simp [d,NatState.put],
    ?_,rfl,rfl,?_⟩
  · intro j jb
    change j < 3 at jb
    change d.mem (p+j)=[key,dest,width][j]!
    have no : p+j≠frame+20 := by omega
    rw [show d.mem (p+j)=e.mem (p+j) by simp [d,NatState.put,Function.update_of_ne no]]
    have forms : j=0 ∨ j=1 ∨ j=2 := by omega
    rcases forms with rfl | rfl | rfl <;>
      simp [e,c,b,NatState.put,
        Function.update_of_ne (by omega : p≠p+1),Function.update_of_ne (by omega : p≠p+2),
        Function.update_of_ne (by omega : p+1≠p+2)]
  · simpa [d,NatState.put,Function.update_of_ne (by omega : 63≠frame+20)] using
      (erHold 63 (by decide) (by decide)).trans frameS
  · intro j low ne outside
    simp [d,e,c,b,a,NatState.put,Function.update_of_ne ne,
      Function.update_of_ne (by omega : j≠p+2),Function.update_of_ne (by omega : j≠p+1),
      Function.update_of_ne (by omega : j≠p),Function.update_of_ne (by omega : j≠59)]

private theorem loReg (r : ℕ) (h : r∈controls) : r < 63 := by simp [controls] at h;omega

theorem solution : NativeErrataPayloadCommit.Spec := by
  constructor
  · intro R frame table i key dest old width s floor room loTable hiTable apart keyFit destFit widthFit
      base start written n atHeader
    have iFit : i < R := by unfold record at hiTable;omega
    have valFit (v : ℕ) (hv : v∈([table,i,key] : List ℕ)) : v < R := by
      simp at hv
      unfold record at hiTable
      omega
    obtain ⟨u,restore,regs,baseU,ui,uo,preserve⟩:=restoreControls
      (R:=R) (frame:=frame) (k:=21) (rs:=controls) (xs:=[table,i,key]) floor (by exact room)
      base rfl (by decide) loReg valFit atHeader
    have read : u.mem 56=table ∧ u.mem 57=i ∧ u.mem 58=key := by simpa [controls] using regs
    obtain ⟨d,run,rows,total,baseD,di,doo,done⟩:=writeFields u floor room loTable hiTable apart keyFit destFit widthFit baseU
      read.1 read.2.1 read.2.2 ((preserve _ (by decide)).trans start) ((preserve _ (by decide)).trans written)
      ((preserve _ (by decide)).trans n)
    exact ⟨d,.seq restore run,rows,total,baseD,di.trans ui,doo.trans uo,
      fun j low ne out=>(done j low ne out).trans (preserve j (fun hj=>by have := loReg j hj;omega))⟩
  · have fits : publish.room := by dsimp [publish,cmds,Cmd.room,Expr.need,NativeErrataCallFrame.address];decide
    exact ⟨(native_save_and_restore_errata_call_frame.2.2 21 controls loReg).2,fits⟩
