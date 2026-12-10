-- Prove2me | solution 1 for DynApproxIdx.Main.native_materialize_dense_rank_array
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T17:35:39.414349+00:00
-- url     : https://prove2.me/submissions/73822d74-96eb-4826-8cf8-75bed0479fae

import Definitions.hex_c8.hex_2f.Def_DynApproxIdx_Main_NativeDenseRanks
open DynApproxIdx.Main DynApproxIdx.Main.NativeDenseRanks DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.NativeNumericFormation (wordsAt)
set_option maxHeartbeats 1500000

private def val (R : ℕ) (s : NatState) (e : Expr) (x : ℕ) : Prop :=
  e.eval s.mem=x ∧ e.small R s.mem
private theorem regVal {R} (s : NatState) (r v : ℕ) (small : r < 64) (eq : s.mem r=v) (fit : v < R) :
    val R s (reg r) v := ⟨eq,Or.inl small,eq ▸ fit⟩

private theorem putValue {R r e s v} (h : val R s e v) : BEval R (.set r e) s 1 (s.put r v) := by
  rw [←h.1]
  exact .set h.2


private def Frame (dest n : ℕ) (s d : NatState) : Prop :=
  ∀j,j≠62 → (j < dest ∨ dest+n ≤ j) → d.mem j=s.mem j

private theorem updateFrame {dest n x} (s : NatState) (value : ℕ) (cond : x=62 ∨ dest ≤ x ∧ x < dest+n) :
    Frame dest n s (s.put x value) := by
  intro j no range
  have neq : j≠x := by
    rintro rfl
    rcases cond with eq | ⟨lo,hi⟩
    · exact no eq
    · omega
  exact Function.update_of_ne neq _ _

private theorem addVal {R s e f a b} (l : val R s e a) (r : val R s f b) : val R s (e+f) (a+b) := by
  refine ⟨?_,l.2,r.2⟩
  change e.eval s.mem+f.eval s.mem=a+b
  rw [l.1,r.1]

private theorem scan {R base n : ℕ} (fuel i : ℕ) (s : NatState) (low : 128 ≤ base) (room : base+n<R)
    (addr : s.mem 17=base) (len : s.mem 1=n) (left : i+fuel=n) (pos : s.mem 62=i)
    (past : ∀j,j < i → s.mem (base+j)=j) :
    ∃ (cost : ℕ) (d : NatState),cost ≤ 3*fuel+1 ∧ BEval R loop s cost d ∧ wordsAt d.mem base (List.range n) ∧
      d.mem 62=n ∧ d.input=s.input ∧ d.output=s.output ∧ Frame base n s d := by
  induction fuel generalizing i s with
  | zero =>
    have iN : i=n := by omega
    have vi:=regVal (R:=R) s 62 i (by decide) pos (by omega)
    have vn:=regVal (R:=R) s 1 n (by decide) len (by omega)
    have done : BEval R loop s 1 s := .stop ⟨vi.2,vn.2⟩ (by rw [vi.1,vn.1,iN])
    refine ⟨1,s,by simp,done,?_,pos.trans iN,rfl,rfl,fun _ _ _=>rfl⟩
    intro j inRange
    have lim : j<n := by simpa using inRange
    rw [getElem!_pos (List.range n) j inRange]
    simpa using past j (by omega)
  | succ f ih =>
    have live : i<n := by omega
    have vi:=regVal (R:=R) s 62 i (by decide) pos (by omega)
    have vn:=regVal (R:=R) s 1 n (by decide) len (by omega)
    have vb:=regVal (R:=R) s 17 base (by decide) addr (by omega)
    let u:=s.put (base+i) i
    have expr:=addVal vb vi
    have ext : Outside 64 ((reg 17+reg 62:Expr).eval s.mem) := by rw [expr.1];exact Or.inr (by omega)
    have save : BEval R (.store (reg 17+reg 62) (reg 62)) s 1 u := by
      change BEval R _ s 1 (s.put (base+i) i)
      rw [←expr.1,←vi.1]
      exact .store expr.2 ext vi.2
    have still : u.mem 62=i := (Function.update_of_ne (by omega : (62:ℕ)≠base+i) _ _).trans pos
    let v:=u.put 62 (i+1)
    have move : BEval R (incr 62) u 1 v := by
      apply putValue
      refine ⟨?_,(regVal (R:=R) u 62 i (by decide) still (by omega)).2,by change 1<R;omega⟩
      change u.mem 62+1=i+1
      rw [still]
    have fu : Frame base n s u := updateFrame s i (Or.inr ⟨by omega,by omega⟩)
    have fv : Frame base n u v := updateFrame u (i+1) (Or.inl rfl)
    have frame : Frame base n s v := fun j ne rg=>(fv j ne rg).trans (fu j ne rg)
    have aV : v.mem 17=base := (frame 17 (by decide) (Or.inl (by omega))).trans addr
    have nV : v.mem 1=n := (frame 1 (by decide) (Or.inl (by omega))).trans len
    have more : ∀j,j < i+1 → v.mem (base+j)=j := by
      intro j jj
      have off : v.mem (base+j)=u.mem (base+j) := Function.update_of_ne (by omega : base+j≠62) _ _
      rw [off]
      by_cases last : j=i
      · subst j
        simp [u,NatState.put]
      · exact (Function.update_of_ne (by omega : base+j≠base+i) _ _).trans (past _ (by omega))
    obtain ⟨k,d,bound,rest,out,idx,ip,ot,preserve⟩:=ih (i+1) v aV nV (by omega) (by simp [v,NatState.put]) more
    have body : BEval R iteration s 2 v := .seq save move
    exact ⟨1+2+k,d,by omega,.more ⟨vi.2,vn.2⟩ (by rw [vi.1,vn.1];exact live) body rest,out,idx,ip,ot,
      fun j ne rg=>(preserve j ne rg).trans (frame j ne rg)⟩

theorem solution : NativeDenseRanks.Spec := by
  constructor
  · intro R base n s low room addr len
    let u:=s.put 62 0
    have prep : BEval R (.set 62 0) s 1 u := .set (by change 0<R;omega)
    have frame : Frame base n s u := updateFrame s 0 (Or.inl rfl)
    have uAddr : u.mem 17=base := (frame 17 (by decide) (Or.inl (by omega))).trans addr
    have uLen : u.mem 1=n := (frame 1 (by decide) (Or.inl (by omega))).trans len
    obtain ⟨k,d,kt,run,pop,idx,ip,ot,keep⟩:=scan n 0 u low room uAddr uLen (by omega) (by simp [u,NatState.put]) (by omega)
    exact ⟨1+k,d,by omega,.seq prep run,pop,idx,ip,ot,fun j ne rg=>(keep j ne rg).trans (frame j ne rg)⟩
  · dsimp [program,loop,iteration,incr,Cmd.room,Expr.need]
    decide
