-- Prove2me | solution 1 for DynApproxIdx.Main.native_append_and_service_dyadic_edits
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T00:29:42.131291+00:00
-- url     : https://prove2.me/submissions/e489b9b5-400d-4487-b20a-324a31255487

import Definitions.hex_07.hex_4e.Def_DynApproxIdx_Main_NativeDyadicEditTick
import Theorems.hex_59.hex_67.Thm_DynApproxIdx_Main_native_service_two_dyadic_edit_records

open DynApproxIdx.Main DynApproxIdx.Main.NativeDyadicEditTick DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.NativeDyadicCatchupService (Queue)
open DynApproxIdx.Main.DyadicEditCatchup (queued serve)

private theorem updateAway (s : NatState) (p j value : ℕ) (ne : j≠p) :
    (s.put p value).mem j=s.mem j := by simp [NatState.put,Function.update_of_ne ne]
private theorem updateAt (s : NatState) (p value : ℕ) :
    (s.put p value).mem p=value := by simp [NatState.put]

private theorem appendRun (R f head : ℕ) (events : List ℕ) (fresh : Option ℕ) (s : NatState)
    (valid : Valid R f head events fresh s) :
    ∃ (cost : ℕ) (d : NatState),cost ≤ 4 ∧ BEval R append s cost d ∧
      Queue R f head (queued events fresh) d ∧ d.input=s.input ∧ d.output=s.output ∧
      ∀i,i∉([39,f+1,head+events.length] : List ℕ) → d.mem i=s.mem i := by
  obtain ⟨old,newFit,tag,fit⟩:=valid
  obtain ⟨floor,gap,endFit⟩:=old.range
  obtain ⟨atFrame,headAt,tailAt⟩:=old.fields
  cases fresh with
  | none =>
    have zero : s.mem 41=0 := tag
    have guard : (0 : Expr).small R s.mem ∧ (reg 41).small R s.mem :=
      ⟨by change 0<R;omega,.inl (by decide),by rw [zero];omega⟩
    have empty : (reg 41).eval s.mem ≤ (0 : Expr).eval s.mem := by change s.mem 41 ≤ 0;omega
    refine ⟨1,s,by decide,.no guard empty (.skip _),?_,rfl,rfl,fun _ _=>rfl⟩
    simpa [queued] using old
  | some event =>
    let tail:=head+events.length
    have atEvent : s.mem 41=event := tag
    have eventRange : 0 < event ∧ event < R := fit _ (by simp)
    have small : tail+1<R := by simp [queued,tail] at newFit ⊢;omega
    have headLow : 128 ≤ tail := by unfold tail;omega
    let a:=s.put 39 tail
    let b:=a.put tail event
    let d:=b.put (f+1) (tail+1)
    have readTail : BEval R (.set 39 (.load (reg 63+1))) s 1 a := by
      have eq : (.load (reg 63+1) : Expr).eval s.mem=tail := by change s.mem (s.mem 63+1)=tail;rw [atFrame,tailAt]
      change BEval R _ s 1 (s.put 39 tail)
      rw [←eq]
      refine .set ⟨⟨⟨.inl (by decide),atFrame.symm ▸ (by omega : f<R)⟩,by change 1<R;omega⟩,.inr ?_,?_⟩
      · change 128 ≤ s.mem 63+1;omega
      · change (.load (reg 63+1) : Expr).eval s.mem<R
        rw [eq];omega
    have a39 : a.mem 39=tail := updateAt _ _ _
    have a41 : a.mem 41=event := (updateAway _ _ _ _ (by decide)).trans atEvent
    have writeEvent : BEval R (.store (reg 39) (reg 41)) a 1 b := by
      change BEval R _ a 1 (a.put tail event)
      rw [←show (reg 39).eval a.mem=tail from a39,←show (reg 41).eval a.mem=event from a41]
      exact .store ⟨.inl (by decide),a39.symm ▸ (by omega : tail<R)⟩ (.inr (by change 128 ≤ a.mem 39;omega))
        ⟨.inl (by decide),a41.symm ▸ eventRange.2⟩
    have b63 : b.mem 63=f := (updateAway _ _ _ _ (by omega)).trans ((updateAway _ _ _ _ (by decide)).trans atFrame)
    have b39 : b.mem 39=tail := (updateAway _ _ _ _ (by omega)).trans a39
    have writeTail : BEval R (.store (reg 63+1) (reg 39+1)) b 1 d := by
      have dst : (reg 63+1).eval b.mem=f+1 := by change b.mem 63+1=f+1;rw [b63]
      have new : (reg 39+1).eval b.mem=tail+1 := by change b.mem 39+1=tail+1;rw [b39]
      change BEval R _ b 1 (b.put (f+1) (tail+1))
      rw [←dst,←new]
      exact .store ⟨⟨.inl (by decide),b63.symm ▸ (by omega : f<R)⟩,by change 1<R;omega⟩
        (.inr (by change 128 ≤ b.mem 63+1;omega)) ⟨⟨.inl (by decide),b39.symm ▸ (by omega : tail<R)⟩,by change 1<R;omega⟩
    have keep (i : ℕ) (a : i≠39) (b : i≠f+1) (c : i≠tail) : d.mem i=s.mem i :=
      (updateAway _ _ _ _ b).trans ((updateAway _ _ _ _ c).trans (updateAway _ _ _ _ a))
    have guard : (0 : Expr).small R s.mem ∧ (reg 41).small R s.mem :=
      ⟨by change 0<R;omega,.inl (by decide),atEvent.symm ▸ eventRange.2⟩
    have accept : (0 : Expr).eval s.mem < (reg 41).eval s.mem := by change 0 < s.mem 41;rw [atEvent];exact eventRange.1
    refine ⟨4,d,le_rfl,.yes guard accept (.seq readTail (.seq writeEvent writeTail)),?_,rfl,rfl,?_⟩
    · refine ⟨⟨floor,gap,newFit⟩,⟨(keep 63 (by decide) (by omega) (by omega)).trans atFrame,
        (keep _ (by omega) (by omega) (by unfold tail;omega)).trans headAt,?_⟩,?_,?_⟩
      · change (b.put (f+1) (tail+1)).mem (f+1)=_
        simp [NatState.put,queued,tail,Nat.add_assoc]
      · intro i hi
        have extent : i < events.length+1 := by simpa [queued] using hi
        by_cases last : i=events.length
        · subst i
          change d.mem tail=(queued events (some event))[events.length]!
          rw [updateAway _ _ _ _ (by unfold tail;omega),updateAt]
          simp [queued,List.getElem?_append_right]
        · have lo : i < events.length := by omega
          rw [keep _ (by omega) (by omega) (by unfold tail;omega),old.data i lo]
          simp [queued,List.getElem?_append_left lo,lo]
      · intro k hk
        rcases List.mem_append.mp hk with h|h
        · exact old.bounds k h
        · have e : k=event := by simpa using h
          exact e ▸ eventRange.2
    · intro i outside
      simp only [List.mem_cons,List.mem_nil_iff,or_false,not_or] at outside
      exact keep _ outside.1 outside.2.1 outside.2.2

theorem solution : NativeDyadicEditTick.Spec := by
  refine ⟨appendRun,?_,?_⟩
  · intro β R f rate head replay applyEdit I state fresh s valid ready init stable
    obtain ⟨a,u,aBound,added,queue,ui,uo,heap⟩:=appendRun R f head state.pending fresh s valid
    obtain ⟨b,d,bBound,served,inv,rest,di,doo⟩:=native_service_two_dyadic_edit_records.1 β R f rate head replay applyEdit I
      (queued state.pending fresh) state.current u ready queue (stable u queue ui uo heap)
    exact ⟨a+b,d,Nat.add_le_add aBound bBound,.seq added served,inv,rest,di.trans ui,doo.trans uo⟩
  · intro replay room
    have ap : append.room := by dsimp [append,appendOne,Cmd.room,Expr.need];decide
    exact ⟨ap,native_service_two_dyadic_edit_records.2 replay room⟩
