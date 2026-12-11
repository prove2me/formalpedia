-- Prove2me | solution 1 for DynApproxIdx.Main.native_read_raw_query_pattern
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T22:51:14.102029+00:00
-- url     : https://prove2.me/submissions/cf7f135e-295b-476d-9865-68822ef65c31

import Definitions.hex_d2.hex_25.Def_DynApproxIdx_Main_NativeRawPatternInput

open DynApproxIdx.Main DynApproxIdx.Main.NativeRawPatternInput DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.NativeNumericFormation (wordsAt)
set_option maxHeartbeats 1500000

private theorem readStep {R base i : ℕ} (u : NatState) (x : ℕ) (next : List ℕ)
    (floor : 128 ≤ base) (room : base+i+1<R) (fit : x<R) (read : u.input=x::next)
    (whereAt : u.mem 16=base) (index : u.mem 62=i) :
    ∃ d,BEval R step u 3 d ∧ d.mem (base+i)=x ∧ d.mem 62=i+1 ∧ d.input=next ∧ d.output=u.output ∧
      ∀j,j≠61 → j≠62 → j≠base+i → d.mem j=u.mem j := by
  let a:={(u.put 61 x) with input:=next}
  have inputRun : BEval R (.read 61) u 1 a := .read read fit
  have addr : (reg 16+reg 62).eval a.mem=base+i  := by
    change a.mem 16+a.mem 62=base+i
    simp [a,NatState.put,whereAt,index]
  have xAt : a.mem 61=x := by simp [a,NatState.put]
  let b:=a.put (base+i) x
  have store : BEval R (.store (reg 16+reg 62) (reg 61)) a 1 b := by
    have proof : (reg 16+reg 62).small R a.mem := by
      exact ⟨⟨Or.inl (by decide),by simp [a,NatState.put,whereAt];omega⟩,
        Or.inl (by decide),by simp [a,NatState.put,index];omega⟩
    have ext : 128 ≤ (reg 16+reg 62).eval a.mem := by rw [addr];omega
    have e : (reg 61).eval a.mem=x := xAt
    change BEval R (.store (reg 16+reg 62) (reg 61)) a 1 (a.put (base+i) x)
    rw [←addr,←e]
    exact .store proof (Or.inr ext) ⟨Or.inl (by decide),xAt.symm ▸ fit⟩
  let d:=b.put 62 (i+1)
  have atI : b.mem 62=i := by simpa [a,b,NatState.put,Function.update_of_ne (by omega : 62≠base+i)] using index
  have advance : BEval R (incr 62) b 1 d := by
    have e : (reg 62+1).eval b.mem=i+1 := by change b.mem 62+1=i+1;rw [atI]
    change BEval R (.set 62 (reg 62+1)) b 1 (b.put 62 (i+1))
    rw [←e]
    exact .set ⟨⟨Or.inl (by decide),atI.symm ▸ (by omega : i<R)⟩,by change 1<R;omega⟩
  refine ⟨d,.seq inputRun (.seq store advance),by simp [d,b,NatState.put,Function.update_of_ne (by omega : base+i≠62)],
    by simp [d,NatState.put],rfl,rfl,?_⟩
  intro j no61 no62 noDest
  simp [d,b,a,NatState.put,Function.update_of_ne no61,Function.update_of_ne no62,Function.update_of_ne noDest]

private theorem readWords {R base total : ℕ} (xs tail : List ℕ) (i : ℕ) (s : NatState)
    (floor : 128 ≤ base) (bounds : base+total<R) (rem : i+xs.length=total)
    (ptr : s.mem 16=base) (limit : s.mem 0=total) (cursor : s.mem 62=i)
    (dataIn : s.input=xs++tail) (values : ∀j∈xs,j<R) :
    ∃ d,BEval R loop s (4*xs.length+1) d ∧ wordsAt d.mem (base+i) xs ∧ d.mem 62=total ∧
      d.input=tail ∧ d.output=s.output ∧ ∀j,preserves (base+i) xs.length j → d.mem j=s.mem j := by
  have guard (v : NatState) (p : ℕ) (less : p ≤ total) (pos : v.mem 62=p) (endAt : v.mem 0=total) :
      (reg 62).small R v.mem ∧ (reg 0).small R v.mem :=
    ⟨⟨Or.inl (by decide),pos.symm ▸ (by omega : p<R)⟩,Or.inl (by decide),endAt.symm ▸ (by omega : total<R)⟩
  induction xs generalizing i s with
  | nil =>
    have eq : i=total := by simpa using rem
    exact ⟨s,.stop (guard s i (by omega) cursor limit) (by change s.mem 0 ≤ s.mem 62;omega),fun _ h=>by simp at h,cursor.trans eq,dataIn,rfl,fun _ _=>rfl⟩
  | cons x xs ih =>
    have remaining : i+1+xs.length=total := by simp at rem;omega
    have on : (reg 62).eval s.mem < (reg 0).eval s.mem := by change s.mem 62 < s.mem 0;omega
    obtain ⟨u,first,ptrWord,new,inU,outU,heapU⟩:=readStep (R:=R) s x (xs++tail) floor (by omega) (values x (by simp))
      dataIn ptr cursor
    obtain ⟨d,more,stored,endAt,di,doo,heapD⟩:=ih (i+1) u remaining
      ((heapU 16 (by decide) (by decide) (by omega)).trans ptr)
      ((heapU 0 (by decide) (by decide) (by omega)).trans limit) new inU (fun j h=>values j (List.mem_cons_of_mem _ h))
    have eval : BEval R loop s (1+3+(4*xs.length+1)) d := .more (guard s i (by omega) cursor limit) on first more
    refine ⟨d,by simpa only [List.length_cons,show 1+3+(4*xs.length+1)=4*(xs.length+1)+1 by omega] using eval,
      ?_,endAt,di,doo.trans outU,?_⟩
    · intro j jb
      cases j with
      | zero =>
        exact (heapD _ ⟨by omega,by omega,Or.inl (by omega)⟩).trans ptrWord
      | succ j =>
        have bound : j<xs.length := by simpa using jb
        simpa [Nat.add_assoc,Nat.add_comm 1 j] using stored j bound
    · intro j off
      have count : (x::xs).length=xs.length+1 := rfl
      exact (heapD _ ⟨off.1,off.2.1,by have := off.2.2;omega⟩).trans (heapU _ off.1 off.2.1 (by have := off.2.2;omega))

theorem solution : NativeRawPatternInput.Spec := by
  constructor
  · intro R base P tail s floor bounds whereAt length input values
    let u:=s.put 62 0
    have run : BEval R (.set 62 0) s 1 u := .set (by change 0<R;omega)
    have baseU : u.mem 16=base := by simpa [u,NatState.put] using whereAt
    have lenU : u.mem 0=P.length := by simpa [u,NatState.put] using length
    obtain ⟨d,read,stored,done,di,doo,heapD⟩:=readWords (R:=R) P tail 0 u floor bounds (by simp) baseU lenU
      (by simp [u,NatState.put]) (by simpa [u,NatState.put] using input) values
    refine ⟨d,?_,by simpa using stored,done,di,doo,?_⟩
    · simpa only [show 1+(4*P.length+1)=4*P.length+2 by omega] using
        (show BEval R program s (1+(4*P.length+1)) d from .seq run read)
    · intro j h
      exact (heapD j (by simpa using h)).trans (by simp [u,NatState.put,Function.update_of_ne h.2.1])
  · dsimp [program,loop,step,incr,Cmd.room,Expr.need]
    decide
