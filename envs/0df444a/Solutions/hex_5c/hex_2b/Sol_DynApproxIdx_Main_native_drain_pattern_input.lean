-- Prove2me | solution 1 for DynApproxIdx.Main.native_drain_pattern_input
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T15:33:13.623647+00:00
-- url     : https://prove2.me/submissions/55cbdf5f-da96-41cf-b74c-be4f327eda6c

import Definitions.hex_fd.hex_41.Def_DynApproxIdx_Main_NativeDrainPatternInput

open DynApproxIdx.Main.NativeDrainPatternInput DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
set_option maxHeartbeats 1500000

private theorem drainStep {R i : ℕ} (regBound : 64<R) (u : NatState) (x : ℕ) (next : List ℕ)
    (fit : x<R) (read : u.input=x::next) (cursor : u.mem 62=i) (nextBound : i+1<R) :
    ∃ d, BEval R step u 2 d ∧ d.mem 62=i+1 ∧ d.input=next ∧ d.output=u.output ∧
      ∀j,j≠61 → j≠62 → d.mem j=u.mem j := by
  let a := {u.put 61 x with input:=next}
  have hr : BEval R (.read 61) u 1 a := .read read fit
  have cursorA : a.mem 62=i := by simp [a,NatState.put,cursor]
  have inc : BEval R (incr 62) a 1 (a.put 62 (i+1)) := by
    have small : (reg 62+1).small R a.mem := by
      have iBound : i<R := Nat.lt_of_succ_lt nextBound
      exact ⟨⟨Or.inl (by decide),cursorA ▸ (by omega : i<R)⟩,by change 1<R; omega⟩
    have eval : (reg 62+1).eval a.mem=i+1 := by change a.mem 62+1=i+1; rw [cursorA]
    change BEval R (.set 62 (reg 62+1)) a 1 (a.put 62 (i+1))
    rw [←eval]
    exact .set small
  refine ⟨a.put 62 (i+1),.seq hr inc,by simp [a,NatState.put],rfl,rfl,?_⟩
  intro j hj61 hj62
  simp [a,NatState.put,Function.update_of_ne hj61,Function.update_of_ne hj62]

private theorem drainWords {R total : ℕ} {regBound : 64<R} (xs tail : List ℕ) (i : ℕ) (s : NatState)
    (bound : total<R) (remaining : i+xs.length=total) (cursor : s.mem 62=i)
    (limit : s.mem 0=total) (input : s.input=xs++tail) (values : ∀j,j∈xs → j<R) :
    ∃ d, BEval R loop s (3*xs.length+1) d ∧ d.mem 62=total ∧
      d.input=tail ∧ d.output=s.output ∧ ∀j,j≠61 → j≠62 → d.mem j=s.mem j := by
  have guard (v : NatState) (p : ℕ) (le : p≤total) (cur : v.mem 62=p) (lim : v.mem 0=total) :
      (reg 62).small R v.mem ∧ (reg 0).small R v.mem := by
    exact ⟨⟨Or.inl (by decide),cur.symm ▸ (by omega : p<R)⟩,
      ⟨Or.inl (by decide),lim.symm ▸ bound⟩⟩
  induction xs generalizing i s with
  | nil =>
    have eq : i=total := by simpa using remaining
    have stop : (reg 0).eval s.mem ≤ (reg 62).eval s.mem := by
      change s.mem 0 ≤ s.mem 62
      rw [cursor,limit,eq]
    refine ⟨s,.stop (guard s i (by omega) cursor limit) stop,?_,?_,rfl,?_⟩
    · simpa [eq] using cursor
    · simpa using input
    · intro j hj61 hj62
      rfl
  | cons x xs ih =>
    have rem : i+1+xs.length=total := by simp at remaining; omega
    have on : (reg 62).eval s.mem < (reg 0).eval s.mem := by
      change s.mem 62 < s.mem 0
      rw [cursor,limit]
      omega
    have iLt : i<total := by
      change s.mem 62<s.mem 0 at on
      rw [cursor,limit] at on
      exact on
    obtain ⟨u,first,next,ui,uo,heapU⟩ := drainStep (R:=R) regBound s x (xs++tail)
      (values x (by simp)) (by simpa using input) cursor (by omega)
    have u0 : u.mem 0=total := (heapU 0 (by decide) (by decide)).trans limit
    obtain ⟨d,more,done,di,doo,heapD⟩ := ih (i+1) u rem
      (by simpa [NatState.put,Function.update_of_ne (by omega : 62≠61)] using next)
      u0
      (by simpa using ui) (by intro j hj; exact values j (by simp [hj]))
    have ev : BEval R loop s (1+2+(3*xs.length+1)) d :=
      .more (guard s i (by omega) cursor limit) on first more
    refine ⟨d,by simpa only [List.length_cons,show 1+2+(3*xs.length+1)=3*(xs.length+1)+1 by omega] using ev,
      done,di,doo.trans uo,?_⟩
    intro j hj61 hj62
    exact (heapD j hj61 hj62).trans (heapU j hj61 hj62)

theorem solution : DynApproxIdx.Main.NativeDrainPatternInput.Spec := by
  constructor
  · intro R P tail s regBound len mem input letters
    let u:=s.put 62 0
    have init : BEval R (.set 62 0) s 1 u := .set (by change 0<R; omega)
    obtain ⟨d,run,done,di,doo,heap⟩ := drainWords (R:=R) (regBound:=regBound) P tail 0 u len (by simp)
      (by simp [u,NatState.put]) (by simpa [u,NatState.put] using mem)
      (by simpa [u,NatState.put] using input) letters
    refine ⟨d,?_,done,di,doo,?_⟩
    · simpa only [show 1+(3*P.length+1)=3*P.length+2 by omega] using
        (show BEval R program s (1+(3*P.length+1)) d from .seq init run)
    · intro j hj
      have hparts : j≠0 ∧ j≠61 ∧ j≠62 := by simpa [scratch] using hj
      have h61 := hparts.2.1
      have h62 := hparts.2.2
      exact (heap j h61 h62).trans (by simp [u,NatState.put,Function.update_of_ne h62])
  · dsimp [program,loop,step,incr,Cmd.room,Expr.need]
    decide
