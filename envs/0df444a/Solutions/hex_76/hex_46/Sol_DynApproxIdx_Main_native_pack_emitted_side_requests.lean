-- Prove2me | solution 1 for DynApproxIdx.Main.native_pack_emitted_side_requests
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T18:24:55.769982+00:00
-- url     : https://prove2.me/submissions/76b1f57f-ed84-4e41-8932-ca7b390c15f7

import Definitions.hex_18.hex_af.Def_DynApproxIdx_Main_NativeEmittedSidePackets
open DynBrooks DynApproxIdx.Main RangeTree.RAM SignatureArena NativeSubstringPassInput NativeEmittedSidePackets
open RangeTree.RAM.Expr (reg)
set_option maxHeartbeats 4200000
set_option maxRecDepth 15000

private theorem putEq (s : NatState) (r v i : ℕ) (neq : i≠r) : (s.put r v).mem i=s.mem i := by
  simp [NatState.put,Function.update_of_ne neq]

private theorem smallReg {R r p : ℕ} (s : NatState) (hr:r<64) (eq:s.mem r=p) (f:p<R) : (reg r).small R s.mem :=
  ⟨.inl hr,eq.trans_lt f⟩

private theorem handlesSame (ids : List ℕ) {s d : NatState} {p : ℕ} (h : Handles s.mem p ids)
    (same : ∀i,p ≤ i → i < p+6*ids.length → d.mem i=s.mem i) : Handles d.mem p ids := by
  induction ids generalizing p with
  | nil => trivial
  | cons x xs ih =>
    refine ⟨(same _ (by omega) (by simp;omega)).trans h.1,?_⟩
    exact ih h.2 (fun i a b=>same i (by omega) (by simp;omega))

private theorem tick (R src dst v : ℕ) (s : NatState) (sl:128 ≤ src) (dl:128 ≤ dst)
    (sc:src+6<R) (dc:dst+3<R) (sm:v<R) (x:s.mem 30=src) (y:s.mem 35=dst) (hit:s.mem (src+5)=v) :
  ∃ d,BEval R NativeEmittedSidePackets.step s 4 d ∧ d.mem 30=src+6 ∧ d.mem 35=dst+3 ∧ d.mem dst=v ∧
    d.input=s.input ∧ d.output=s.output ∧ ∀i,i∉changed → i≠dst → d.mem i=s.mem i := by
  let a:=s.put 54 v
  let b:=a.put dst v
  let c:=b.put 30 (src+6)
  let d:=c.put 35 (dst+3)
  have i0 (i:ℕ) (h:i≠54) : a.mem i=s.mem i := putEq _ _ _ _ h
  have i1 (i:ℕ) (h:i≠dst) : b.mem i=a.mem i := putEq _ _ _ _ h
  have i2 (i:ℕ) (h:i≠30) : c.mem i=b.mem i := putEq _ _ _ _ h
  have i3 (i:ℕ) (h:i≠35) : d.mem i=c.mem i := putEq _ _ _ _ h
  have read : (cell 30 5).eval s.mem=v := by change s.mem (s.mem 30+5)=v;rw [x,hit]
  have a0 : BEval R (.set 54 (cell 30 5)) s 1 a := by
    change BEval _ _ _ _ (s.put 54 v)
    rw [←read]
    exact .set ⟨⟨smallReg s (by decide) x (by omega),by change 5<R;omega⟩,
      .inr (by change 128 ≤ s.mem 30+5;omega),read.trans_lt sm⟩
  have y' : a.mem 35=dst := (i0 _ (by decide)).trans y
  have h54 : a.mem 54=v := by simp [a,NatState.put]
  have a1 : BEval R (.store (reg 35) (reg 54)) a 1 b := by
    change BEval _ _ _ _ (a.put dst v)
    have run : BEval R (.store (reg 35) (reg 54)) a 1 _ := .store (smallReg a (by decide) y' (by omega))
      (.inr (by change 128 ≤ a.mem 35;omega)) (smallReg a (by decide) h54 sm)
    simpa only [Expr.eval,y',h54] using run
  have x' : b.mem 30=src := (i1 _ (by omega)).trans ((i0 _ (by decide)).trans x)
  have y'' : c.mem 35=dst := (i2 _ (by decide)).trans ((i1 _ (by omega)).trans y')
  have a2 : BEval R (.set 30 (reg 30+6)) b 1 c := by
    change BEval _ _ _ _ (b.put 30 (src+6))
    rw [←x'];exact .set ⟨smallReg b (by decide) x' (by omega),by change 6<R;omega⟩
  have a3 : BEval R (.set 35 (reg 35+3)) c 1 d := by
    change BEval _ _ _ _ (c.put 35 (dst+3))
    rw [←y''];exact .set ⟨smallReg c (by decide) y'' (by omega),by change 3<R;omega⟩
  refine ⟨d,.seq a0 (.seq a1 (.seq a2 a3)),?_,by simp [d,NatState.put],?_,rfl,rfl,?_⟩
  · rw [i3 _ (by decide)];simp [c,NatState.put]
  · rw [i3 _ (by omega),i2 _ (by omega)];simp [b,NatState.put]
  · intro j h new
    simp only [changed,Finset.mem_insert,Finset.mem_singleton,not_or] at h
    exact (i3 _ h.2.1).trans ((i2 _ h.1).trans ((i1 _ new).trans (i0 _ h.2.2)))

theorem solution : NativeEmittedSidePackets.Spec := by
  refine ⟨?_,?_⟩
  · intro R src dst ids
    induction ids generalizing src dst with
    | nil =>
      intro s sl dl sc dc sep fits x lim y ready
      have check : (reg 30).small R s.mem ∧ (reg 29).small R s.mem := ⟨smallReg s (by decide) x (by simpa using sc), smallReg s (by decide) lim (by simpa using sc)⟩
      refine ⟨s,.stop check (by change s.mem 29 ≤ s.mem 30;simpa [lim,x]),?_,?_,?_,rfl,rfl,fun _ _ _=>rfl⟩
      · simpa using x
      · simpa using y
      · simp [AtIds]
    | cons h hs ih =>
      intro s sl dl sc dc sep fits x lim y ready
      have arg : h<R := fits h (by simp)
      have cc : src+6<R := by simp only [List.length_cons] at sc;omega
      have dd : dst+3<R := by simp only [List.length_cons] at dc;omega
      obtain ⟨u,act,ux,uy,hd,ui,uo,fr⟩:=tick R src dst h s sl dl cc dd arg x y ready.1
      have last : u.mem 29=src+6+6*hs.length := by
        rw [fr 29 (by decide) (by omega),lim,List.length_cons];omega
      have stable : Handles u.mem (src+6) hs := by
        apply handlesSame hs ready.2
        intro i low high
        have other : i≠dst := by simp only [List.length_cons] at sep;omega
        exact fr i (by simp [changed];omega) other
      obtain ⟨d,more,rx,ry,ids,di,doo,frame⟩:=ih (src+6) (dst+3) u (by omega) (by omega)
        (by simp only [List.length_cons] at sc;omega) (by simp only [List.length_cons] at dc;omega)
        (by simp only [List.length_cons] at sep;omega) (fun i hi=>fits i (List.mem_cons_of_mem _ hi)) ux last uy stable
      have cmp : (reg 30).small R s.mem ∧ (reg 29).small R s.mem := ⟨smallReg s (by decide) x (by omega),smallReg s (by decide) lim sc⟩
      have impl : BEval R program s (1+4+(5*hs.length+1)) d :=
        .more cmp (by change s.mem 30<s.mem 29; rw [x,lim,List.length_cons];omega) act more
      refine ⟨d,by rw [show 5*(h::hs).length+1=1+4+(5*hs.length+1) by simp [Nat.mul_add];omega];exact impl,?_,?_,?_,di.trans ui,doo.trans uo,?_⟩
      · rw [rx,List.length_cons];omega
      · rw [ry,List.length_cons];omega
      · intro i hi
        cases i with
        | zero =>
          simpa using (frame dst (by simp [changed];omega) (.inl (by omega))).trans hd
        | succ i =>
          have valid : i < hs.length := by simp only [List.length_cons] at hi;omega
          simpa only [List.getElem!_cons_succ,show dst+3*(i+1)=dst+3+3*i by omega] using ids i valid
      · intro i nr away
        have q : i≠dst := by simp only [List.length_cons] at away;omega
        have w : i < dst+3 ∨ dst+3+3*hs.length ≤ i := by simp only [List.length_cons] at away;omega
        exact (frame i nr w).trans (fr i nr q)
  · dsimp [NativeEmittedSidePackets.program,NativeEmittedSidePackets.step,cell,pointer,Cmd.room,Expr.need]
    decide
