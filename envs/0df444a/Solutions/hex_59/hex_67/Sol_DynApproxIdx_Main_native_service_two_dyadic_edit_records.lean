-- Prove2me | solution 1 for DynApproxIdx.Main.native_service_two_dyadic_edit_records
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T23:51:39.324701+00:00
-- url     : https://prove2.me/submissions/e635ec42-8203-4152-8a5d-14e41d32bfb7

import Definitions.hex_26.hex_57.Def_DynApproxIdx_Main_NativeDyadicCatchupService
import Theorems.hex_f2.hex_0e.Thm_DynApproxIdx_Main_native_save_and_restore_errata_call_frame

open DynApproxIdx.Main DynApproxIdx.Main.NativeDyadicCatchupService DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.NativeNumericFormation (wordsAt)

private theorem updateAway (s : NatState) (p j value : ℕ) (ne : j≠p) :
    (s.put p value).mem j=s.mem j := by simp [NatState.put,Function.update_of_ne ne]
private theorem updateAt (s : NatState) (p value : ℕ) :
    (s.put p value).mem p=value := by simp [NatState.put]

private theorem service : NativeDyadicCatchupService.Part := by
  intro β R f rate h replay applyEdit I events x s ready queue live
  obtain ⟨floor,gap,stopFit⟩:=queue.range
  obtain ⟨frame,head,tail⟩:=queue.fields
  have hf : h<R := by omega
  have fFit : f+2 < R := by omega
  have words : wordsAt s.mem (f+0) [h,h+events.length] := by
    intro i hi
    have choices : i=0 ∨ i=1 := by simp at hi;omega
    rcases choices with rfl|rfl <;> simp [head,tail]
  obtain ⟨u,prep,fields,frameU,ui,uo,heapU⟩:=
    native_save_and_restore_errata_call_frame.2.1 R f 0 [38,39] [h,h+events.length] s
      floor (by simpa using fFit) frame rfl (by decide)
      (by intro a hit;simp at hit;rcases hit with rfl|rfl <;> decide)
      (by intro a hit;simp at hit;rcases hit with rfl|rfl <;> assumption) words
  have hAt : u.mem 38=h := fields 0 38 h rfl rfl
  have tAt : u.mem 39=h+events.length := fields 1 39 (h+events.length) rfl rfl
  have inv := ready.stable x s u live ui uo (fun j off=>heapU j (by simp at off ⊢;tauto))
  have g : (reg 38).small R u.mem ∧ (reg 39).small R u.mem :=
    ⟨⟨.inl (by decide),hAt.symm ▸ hf⟩,.inl (by decide),tAt.symm ▸ stopFit⟩
  cases events with
  | nil =>
    have no : (reg 39).eval u.mem ≤ (reg 38).eval u.mem := by change u.mem 39≤u.mem 38;simpa [hAt,tAt]
    have same : Queue R f h [] u :=
      ⟨⟨floor,gap,stopFit⟩,⟨frameU,(heapU _ (by simp;omega)).trans head,
        (heapU _ (by simp;omega)).trans tail⟩,by simp [wordsAt],by simp⟩
    exact ⟨2+1,u,by omega,.seq prep (.no g no (.skip _)),by simpa using inv,by simpa using same,ui,uo⟩
  | cons entry es =>
    have yes : (reg 38).eval u.mem < (reg 39).eval u.mem := by change u.mem 38<u.mem 39;simp [hAt,tAt]
    have entryFit : entry<R := queue.bounds entry (by simp)
    have first : s.mem h=entry := by simpa using queue.data 0 (by simp)
    have entryAt : u.mem h=entry := (heapU _ (by simp;omega)).trans first
    let a:=u.put 40 entry
    have load : BEval R (.set 40 (.load (reg 38))) u 1 a := by
      have small : (.load (reg 38) : Expr).small R u.mem := by
        refine ⟨g.1,Or.inr (by change 128 ≤ u.mem 38;omega),?_⟩
        change u.mem (u.mem 38)<R
        rwa [hAt,entryAt]
      have eq : (.load (reg 38) : Expr).eval u.mem=entry := by change u.mem (u.mem 38)=entry;rw [hAt,entryAt]
      change BEval R (.set 40 (.load (reg 38))) u 1 (u.put 40 entry)
      rw [←eq];exact .set small
    have a63 := (updateAway u 40 63 entry (by decide)).trans frameU
    have a38 := (updateAway u 40 38 entry (by decide)).trans hAt
    let v:=a.put f (h+1)
    have store : BEval R (.store (reg 63) (reg 38+1)) a 1 v := by
      have eq : (reg 38+1).eval a.mem=h+1 := by change a.mem 38+1=h+1;rw [a38]
      change BEval R (.store (reg 63) (reg 38+1)) a 1 (a.put f (h+1))
      have physical : (reg 63).eval a.mem=f := a63
      rw [←physical,←eq]
      exact .store ⟨.inl (by decide),a63.symm ▸ (by omega : f<R)⟩ (.inr (by change 128 ≤ a.mem 63;rw [a63];exact floor))
        ⟨⟨.inl (by decide),a38.symm ▸ hf⟩,by change 1<R;omega⟩
    have heapV (j : ℕ) (off : j∉([38,39,40,f] : List ℕ)) : v.mem j=s.mem j := by
      simp only [List.mem_cons,List.mem_nil_iff,or_false,not_or] at off
      exact (updateAway a f j _ off.2.2.2).trans ((updateAway u 40 j _ off.2.2.1).trans
        (heapU _ (by simp [off.1,off.2.1])))
    have newInv := ready.stable x s v live ui uo heapV
    have newHead : v.mem f=h+1 := updateAt _ _ _
    have newFrame : v.mem 63=f := (updateAway _ _ _ _ (by omega)).trans a63
    have newTail : v.mem (f+1)=h+1+es.length := by
      rw [heapV _ (by simp;omega),tail]
      simp;omega
    have queueV : Queue R f (h+1) es v := by
      refine ⟨⟨floor,by omega,by simpa [Nat.add_assoc,Nat.add_comm 1] using stopFit⟩,⟨newFrame,newHead,newTail⟩,?_,?_⟩
      · intro j hj
        have atOld : j+1<(entry::es).length := by simp;omega
        have old := queue.data (j+1) atOld
        rw [heapV _ (by simp;omega)]
        simpa [Nat.add_assoc,Nat.add_comm 1] using old
      · intro z hz
        exact queue.bounds _ (List.mem_cons_of_mem _ hz)
    have arg : v.mem 40=entry := (updateAway _ _ _ _ (by omega)).trans (updateAt _ _ _)
    obtain ⟨cost,d,cap,body,next,queueD,di,doo⟩:=ready.replayReady x (h+1) entry es v newInv queueV arg entryFit
    refine ⟨2+(1+(2+cost)),d,by omega,.seq prep (.yes g yes (.seq (.seq load store) body)),
      by simpa using next,by simpa using queueD,di.trans ui,doo.trans uo⟩

theorem solution : NativeDyadicCatchupService.Spec := by
  constructor
  · intro β R f rate h replay applyEdit I events x s ready queue live
    obtain ⟨a,u,aBound,step,inv,mid,ui,uo⟩:=service β R f rate h replay applyEdit I events x s ready queue live
    obtain ⟨b,d,bBound,again,final,last,di,doo⟩:=service β R f rate (h+min 1 events.length) replay applyEdit I
      (events.drop 1) ((events.take 1).foldl applyEdit x) u ready mid inv
    have bound : a+b≤2*(rate+5) := by omega
    refine ⟨a+b,d,bound,.seq step again,?_,?_,di.trans ui,doo.trans uo⟩
    · cases events with
      | nil => simpa using final
      | cons a xs => cases xs <;> simpa using final
    · cases events with
      | nil => simpa using last
      | cons a xs => cases xs <;> simpa [Nat.add_assoc] using last
  · intro replay room
    have fetchRoom := (native_save_and_restore_errata_call_frame.2.2 0 [38,39] (by
      intro r h;simp at h;rcases h with rfl|rfl <;> decide)).2
    have popRoom : pop.room := by dsimp [pop,Cmd.room,Expr.need];decide
    have oneRoom : (one replay).room := ⟨fetchRoom,⟨by dsimp [Expr.need];decide,⟨popRoom,room⟩,trivial⟩⟩
    exact ⟨oneRoom,oneRoom⟩
