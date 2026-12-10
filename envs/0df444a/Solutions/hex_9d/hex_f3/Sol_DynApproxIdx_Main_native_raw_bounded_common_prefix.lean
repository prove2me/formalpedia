-- Prove2me | solution 1 for DynApproxIdx.Main.native_raw_bounded_common_prefix
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T17:36:56.083026+00:00
-- url     : https://prove2.me/submissions/937bbec4-626f-4bde-9372-3e2bf6ad2e9a

import Definitions.hex_6f.hex_e1.Def_DynApproxIdx_Main_NativeRawPrefix
open DynBrooks DynApproxIdx.Main RangeTree.RAM NativeNumericFormation ErrataDivergence NativeRawPrefix
open RangeTree.RAM.Expr (reg)
set_option maxHeartbeats 3200000

private theorem keep (s : NatState) (p v j : ℕ) (h : j≠p) : (s.put p v).mem j=s.mem j := by
  simp [NatState.put,Function.update_of_ne h]
private theorem atReg {R r v : ℕ} (s : NatState) (lo : r < 64) (fit : v < R) (eq : s.mem r=v) : (reg r).small R s.mem :=
  ⟨.inl lo,eq.trans_lt fit⟩
private theorem setVal {R r v : ℕ} {e : Expr} (s : NatState) (h : e.small R s.mem) (eq : e.eval s.mem=v) :
    BEval R (.set r e) s 1 (s.put r v) := by rw [←eq];exact .set h

private theorem transfer {R a b p q bound xs ys} {s d : NatState} (input : Input R a b p q bound xs ys s)
    (frame : ∀j,j≠22 → j≠25 → d.mem j=s.mem j) : Input R a b p q bound xs ys d := by
  obtain ⟨alo,blo,ar,br,al,bl,ax,bx,aw,bw,r16,r17,r19,r20⟩:=input
  exact ⟨alo,blo,ar,br,al,bl,ax,bx,fun i hi=>(frame _ (by omega) (by omega)).trans (aw i hi),
    fun i hi=>(frame _ (by omega) (by omega)).trans (bw i hi),
    (frame _ (by decide) (by decide)).trans r16,(frame _ (by decide) (by decide)).trans r17,
    (frame _ (by decide) (by decide)).trans r19,(frame _ (by decide) (by decide)).trans r20⟩

private theorem observe (R a b p q bound i : ℕ) (xs ys : List ℕ) (s : NatState) (input : Input R a b p q bound xs ys s)
    (atEnd : i < bound) (ri : s.mem 22=i) : ∃ (hx : p+i < xs.length) (hy : q+i < ys.length),
    charA.small R s.mem ∧ charB.small R s.mem ∧ charA.eval s.mem=xs[p+i] ∧ charB.eval s.mem=ys[q+i] := by
  obtain ⟨alo,blo,ar,br,al,bl,ax,bx,aw,bw,r16,r17,r19,r20⟩:=input
  have hz : i < R := by omega
  have h0 : p+i < xs.length := by omega
  have h1 : q+i < ys.length := by omega
  have xval : s.mem (a+(p+i))=xs[p+i] := by rw [aw _ h0,getElem!_pos xs _ h0]
  have yval : s.mem (b+(q+i))=ys[q+i] := by rw [bw _ h1,getElem!_pos ys _ h1]
  have readA : (reg 16+reg 19+reg 22 : Expr).eval s.mem=a+(p+i) := by
    change s.mem 16+s.mem 19+s.mem 22=_;rw [r16,r19,ri,Nat.add_assoc]
  have readB : (reg 17+reg 20+reg 22 : Expr).eval s.mem=b+(q+i) := by
    change s.mem 17+s.mem 20+s.mem 22=_;rw [r17,r20,ri,Nat.add_assoc]
  refine ⟨h0,h1,⟨⟨⟨atReg s (by decide) (by omega) r16,atReg s (by decide) (by omega) r19⟩,atReg s (by decide) hz ri⟩,?_,?_⟩,
    ⟨⟨⟨atReg s (by decide) (by omega) r17,atReg s (by decide) (by omega) r20⟩,atReg s (by decide) hz ri⟩,?_,?_⟩,?_,?_⟩
  · rw [readA];exact .inr (by omega)
  · rw [readA,xval];exact ax _ (List.getElem_mem h0)
  · rw [readB];exact .inr (by omega)
  · rw [readB,yval];exact bx _ (List.getElem_mem h1)
  · change s.mem ((reg 16+reg 19+reg 22 : Expr).eval s.mem)=_ ;rw [readA,xval]
  · change s.mem ((reg 17+reg 20+reg 22 : Expr).eval s.mem)=_ ;rw [readB,yval]

private theorem finishScan (R bound i : ℕ) (s : NatState) (live : i < bound) (lim : bound < R) (ri : s.mem 22=i) (rb : s.mem 25=bound)
    (wide : charA.small R s.mem ∧ charB.small R s.mem) (neq : charA.eval s.mem≠charB.eval s.mem) :
    ∃ cost d,cost ≤ 5 ∧ BEval R loop s cost d ∧ d.mem 22=i ∧ d.input=s.input ∧ d.output=s.output ∧ ∀j,j≠22 → j≠25 → d.mem j=s.mem j := by
  let d:=s.put 25 i
  have reg22 := atReg (R:=R) s (by decide) (by omega) ri
  have test : (reg 22).small R s.mem ∧ (reg 25).small R s.mem := ⟨reg22,atReg s (by decide) lim rb⟩
  have open_ : (reg 22).eval s.mem < (reg 25).eval s.mem := by change s.mem 22 < s.mem 25;rw [ri,rb];exact live
  have action : BEval R stop s 1 d := setVal s reg22 ri
  have dr : d.mem 22=i := ri
  have dn : d.mem 25=i := by simp [d,NatState.put]
  have closed : BEval R loop d 1 d := .stop ⟨atReg d (by decide) (by omega) dr,atReg d (by decide) (by omega) dn⟩
    (by change d.mem 25 ≤ d.mem 22;rw [dr,dn])
  rcases lt_or_gt_of_ne neq with h|h
  · exact ⟨4,d,by decide,.more test open_ (.yes wide h action) closed,dr,rfl,rfl,fun j _ h=>keep _ _ _ _ h⟩
  · exact ⟨5,d,by decide,.more test open_ (.no wide h.le (.yes wide.symm h action)) closed,dr,rfl,rfl,fun j _ h=>keep _ _ _ _ h⟩

private theorem scan (R a b p q bound i : ℕ) (xs ys : List ℕ) (s : NatState) (input : Input R a b p q bound xs ys s)
    (le : i ≤ bound) (ri : s.mem 22=i) (rb : s.mem 25=bound) :
    ∃ cost d,cost ≤ 4*(bound-i)+5 ∧ BEval R loop s cost d ∧
      d.mem 22=i+min (bound-i) (lcp (xs.drop (p+i)) (ys.drop (q+i))) ∧
      d.input=s.input ∧ d.output=s.output ∧ ∀j,j≠22 → j≠25 → d.mem j=s.mem j := by
  have limit : bound < R := by have a:=input.2.2.1;have b:=input.2.2.2.2.1;omega
  have counter := atReg (R:=R) s (by decide) (by omega) ri
  have test : (reg 22).small R s.mem ∧ (reg 25).small R s.mem := ⟨counter,atReg s (by decide) limit rb⟩
  by_cases live : i < bound
  · obtain ⟨hx,hy,smA,smB,va,vb⟩:=observe R a b p q bound i xs ys s input live ri
    have dropA : xs.drop (p+i)=xs[p+i]::xs.drop (p+i+1) := List.drop_eq_getElem_cons hx
    have dropB : ys.drop (q+i)=ys[q+i]::ys.drop (q+i+1) := List.drop_eq_getElem_cons hy
    by_cases same : xs[p+i]=ys[q+i]
    · let u:=s.put 22 (i+1)
      have testEq : charA.eval s.mem=charB.eval s.mem := va.trans (same.trans vb.symm)
      have turn : BEval R (incr 22) s 1 u := setVal s ⟨counter,by change 1 < R;omega⟩ (by change s.mem 22+1=i+1;rw [ri])
      have actual : BEval R next s 3 u := .no ⟨smA,smB⟩ testEq.ge (.no ⟨smB,smA⟩ testEq.le turn)
      have frame (j : ℕ) (ne : j≠22) (_ : j≠25) : u.mem j=s.mem j := keep _ _ _ _ ne
      have u22 : u.mem 22=i+1 := by simp [u,NatState.put]
      have u25 : u.mem 25=bound := rb
      obtain ⟨k,d,kt,run,answer,di,doo,df⟩:=scan R a b p q bound (i+1) xs ys u (transfer input frame) (by omega) u22 u25
      refine ⟨1+3+k,d,by omega,.more test (by change s.mem 22 < s.mem 25;rw [ri,rb];exact live) actual run,?_,di,doo,?_⟩
      · rw [dropA,dropB]
        simp only [lcp,same,if_true]
        rw [show p+(i+1)=p+i+1 by omega,show q+(i+1)=q+i+1 by omega] at answer
        omega
      · exact fun j h1 h2=>(df j h1 h2).trans (frame j h1 h2)
    · have diff : charA.eval s.mem≠charB.eval s.mem := fun eq=>same (va.symm.trans (eq.trans vb))
      obtain ⟨k,d,kt,run,ans,di,doo,frame⟩:=finishScan R bound i s live limit ri rb ⟨smA,smB⟩ diff
      refine ⟨k,d,by omega,run,?_,di,doo,frame⟩
      rw [dropA,dropB];simpa [lcp,same] using ans
  · have eq : i=bound := by omega
    have stop : BEval R loop s 1 s := .stop test (by change s.mem 25 ≤ s.mem 22;rw [ri,rb,eq])
    exact ⟨1,s,by omega,stop,by simpa [eq] using ri,rfl,rfl,fun _ _ _=>rfl⟩
termination_by bound-i
decreasing_by omega

theorem solution : NativeRawPrefix.Spec := by
  refine ⟨?_,?_⟩
  · intro R a b p q bound xs ys s input init
    let u:=s.put 22 0
    let v:=u.put 25 bound
    have boundR : bound < R := by have a:=input.2.2.1;have b:=input.2.2.2.2.1;omega
    have start : BEval R (.set 22 0) s 1 u := .set (by change 0 < R;omega)
    have u21 : u.mem 21=bound := init
    have set : BEval R (.set 25 (reg 21)) u 1 v := setVal u (atReg u (by decide) boundR u21) u21
    have vframe (j : ℕ) (h22 : j≠22) (h25 : j≠25) : v.mem j=s.mem j := (keep _ _ _ _ h25).trans (keep _ _ _ _ h22)
    have v22 : v.mem 22=0 := by simp [v,u,NatState.put]
    have v25 : v.mem 25=bound := by simp [v,NatState.put]
    obtain ⟨n,d,nt,run,answer,di,doo,frame⟩:=scan R a b p q bound 0 xs ys v (transfer input vframe) (Nat.zero_le _) v22 v25
    refine ⟨1+(1+n),d,by omega,.seq start (.seq set (.seq run (.skip _))),by simpa using answer,di,doo,?_⟩
    exact fun j a b=>(frame j a b).trans (vframe j a b)
  · dsimp [NativeRawPrefix.program,cmds,loop,next,stop,incr,charA,charB,Cmd.room,Expr.need]
    decide
