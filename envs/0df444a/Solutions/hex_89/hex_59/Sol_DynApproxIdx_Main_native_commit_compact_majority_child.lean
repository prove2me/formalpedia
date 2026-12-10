-- Prove2me | solution 1 for DynApproxIdx.Main.native_commit_compact_majority_child
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T17:44:22.216492+00:00
-- url     : https://prove2.me/submissions/1fde7725-0e49-4068-8232-be7ace81f790

import Definitions.hex_e6.hex_fe.Def_DynApproxIdx_Main_NativeMajorityChoose

open DynApproxIdx.Main DynApproxIdx.Main.NativeMajorityChoose DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.NativeRopePrefix (value put slot)
open DynApproxIdx.Main.CompactMajorityReference (Window amount)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private def val (R : ℕ) (s : NatState) (e : Expr) (x : ℕ) : Prop :=
  e.eval s.mem=x ∧ e.small R s.mem
private theorem stored {R g : ℕ} (s : NatState) (r v : ℕ) (r6 : s.mem 6=g) (rlo : 128 ≤ g)
    (room : g+r<R) (hit : s.mem (g+r)=v) (fit : v<R) :
    val R s (value r) v := by
  have addr : (slot r).eval s.mem=g+r := by change s.mem 6+r=g+r;rw [r6]
  refine ⟨?_,?_,?_,?_⟩
  · change s.mem ((slot r).eval s.mem)=v
    rw [addr,hit]
  · exact ⟨⟨Or.inl (by decide),r6 ▸ (by omega)⟩,by change r<R;omega⟩
  · rw [addr]
    exact Or.inr (by omega)
  · rw [addr,hit]
    exact fit

private theorem regVal {R} (s : NatState) (r v : ℕ) (small : r<64) (eq : s.mem r=v) (fit : v<R) :
    val R s (reg r) v := ⟨eq,Or.inl small,eq ▸ fit⟩

private theorem putValue {R r e s v} (h : val R s e v) : BEval R (.set r e) s 1 (s.put r v) := by
  rw [←h.1]
  exact .set h.2


private theorem storeValue {R g} (s : NatState) (j : ℕ) (e : Expr) (x : ℕ) (high : 128 ≤ g) (fit : g+j<R)
    (r6 : s.mem 6=g) (ok : val R s e x) :
    BEval R (put j e) s 1 (s.put (g+j) x) := by
  have loc : (slot j).eval s.mem=g+j := by change s.mem 6+j=g+j;rw [r6]
  have small : (slot j).small R s.mem := ⟨(regVal s 6 g (by decide) r6 (by omega)).2,by change j<R;omega⟩
  have ext : Outside 64 ((slot j).eval s.mem) := by rw [loc];exact Or.inr (by omega)
  change BEval R (.store (slot j) e) s 1 (s.put (g+j) x)
  rw [←loc,←ok.1]
  exact .store small ext ok.2


private theorem stateStop {R g d : ℕ} (v : Window) (s : NatState) (gLow : 128 ≤ g) (room : g+30<R) (dfit : d<R)
    (inputs : State g v true s) (shared : s.mem (g+26)=d) :
    ∃ t,BEval R stop s 2 t ∧ State g ⟨v.lo,v.hi,d⟩ false t ∧ t.input=s.input ∧ t.output=s.output ∧
      ∀j,Held g j → t.mem j=s.mem j := by
  obtain ⟨base,alo,ahi,aoff,alive⟩:=inputs
  let u:=s.put (g+22) d
  let t:=u.put (g+28) 0
  have data := stored (R:=R) s 26 d base gLow (by omega) shared dfit
  have one : BEval R (put 22 (value 26)) s 1 u := storeValue s 22 _ d gLow (by omega) base data
  have ukeep (j : ℕ) (h : j≠g+22) : u.mem j=s.mem j := Function.update_of_ne h _ _
  have gU : u.mem 6=g := (ukeep 6 (by omega)).trans base
  have two : BEval R (put 28 0) u 1 t := storeValue u 28 _ 0 gLow (by omega) gU ⟨rfl,by change 0<R;omega⟩
  have frame (j : ℕ) (a : j≠g+22) (b : j≠g+28) : t.mem j=s.mem j := (Function.update_of_ne b _ _).trans (ukeep j a)
  refine ⟨t,.seq one (.seq two (.skip _)),⟨?_,?_,?_,?_,?_⟩,rfl,rfl,?_⟩
  · exact (frame _ (by omega) (by omega)).trans base
  · exact (frame _ (by omega) (by omega)).trans alo
  · exact (frame _ (by omega) (by omega)).trans ahi
  · simp [t,u,NatState.put,Function.update_of_ne (by omega : g+22≠g+28)]
  · simp [t,NatState.put]
  · intro j h
    exact frame j h.2.2.1 h.2.2.2

private theorem stateGo {R g d lo hi : ℕ} (v : Window) (s : NatState) (gLow : 128 ≤ g) (room : g+30<R)
    (dfit : d+1<R) (lfit : lo<R) (hfit : hi<R) (inputs : State g v true s)
    (shared : s.mem (g+26)=d) (atLo : s.mem (g+27)=lo) (atHi : s.mem 60=hi) :
    ∃ t,BEval R descend s 3 t ∧ State g ⟨lo,hi,d+1⟩ true t ∧
      t.input=s.input ∧ t.output=s.output ∧ ∀j,Held g j → t.mem j=s.mem j := by
  obtain ⟨base,alo,ahi,aoff,alive⟩:=inputs
  let u:=s.put (g+20) lo
  let w:=u.put (g+21) hi
  let t:=w.put (g+22) (d+1)
  have lower := stored (R:=R) s 27 lo base gLow (by omega) atLo lfit
  have one : BEval R (put 20 (value 27)) s 1 u := storeValue s 20 _ lo gLow (by omega) base lower
  have ukeep (j : ℕ) (h : j≠g+20) : u.mem j=s.mem j := Function.update_of_ne h _ _
  have gU : u.mem 6=g := (ukeep 6 (by omega)).trans base
  have r60 : u.mem 60=hi := (ukeep 60 (by omega)).trans atHi
  have two : BEval R (put 21 (reg 60)) u 1 w := storeValue u 21 _ hi gLow (by omega) gU (regVal u 60 hi (by decide) r60 hfit)
  have wkeep (j : ℕ) (a : j≠g+20) (b : j≠g+21) : w.mem j=s.mem j := (Function.update_of_ne b _ _).trans (ukeep j a)
  have gW : w.mem 6=g := (wkeep 6 (by omega) (by omega)).trans base
  have common : w.mem (g+26)=d := (wkeep _ (by omega) (by omega)).trans shared
  have read := stored (R:=R) w 26 d gW gLow (by omega) common (by omega)
  have next : val R w (value 26+1) (d+1) := by
    refine ⟨?_,read.2,by change 1<R;omega⟩
    change (value 26).eval w.mem+1=d+1
    rw [read.1]
  have three : BEval R (put 22 (value 26+1)) w 1 t := storeValue w 22 _ (d+1) gLow (by omega) gW next
  have keep (j : ℕ) (a : j≠g+20) (b : j≠g+21) (c : j≠g+22) : t.mem j=s.mem j :=
    (Function.update_of_ne c _ _).trans (wkeep j a b)
  refine ⟨t,.seq one (.seq two (.seq three (.skip _))),⟨?_,?_,?_,?_,?_⟩,rfl,rfl,?_⟩
  · exact (keep _ (by omega) (by omega) (by omega)).trans base
  · simp [t,w,u,NatState.put]
  · simp [t,w,NatState.put]
  · simp [t,NatState.put]
  · exact (keep _ (by omega) (by omega) (by omega)).trans alive
  · intro j h
    exact keep j h.1 h.2.1 h.2.2.1

theorem solution : NativeMajorityChoose.Spec := by
  refine ⟨?_,?_,?_,?_⟩
  · intro R g d v s gLow room fit iv cd
    exact stateStop v s gLow room fit iv cd
  · intro R g d lo hi v s gLow room dc vc loR hiR valid iv cd al ah active out
    obtain ⟨base,olderL,olderH,olderD,running⟩:=iv
    have rL:=stored (R:=R) s 20 v.lo base gLow (by omega) olderL (by omega)
    have rH:=stored (R:=R) s 21 v.hi base gLow (by omega) olderH vc
    have low:=stored (R:=R) s 27 lo base gLow (by omega) al loR
    have high:=regVal (R:=R) s 60 hi (by decide) ah hiR
    have old : val R s (value 21-value 20) (amount v) := by
      refine ⟨?_,rH.2,rL.2⟩
      change (value 21).eval s.mem-(value 20).eval s.mem=v.hi-v.lo
      rw [rH.1,rL.1]
    have new : val R s (2*(reg 60-value 27)) (2*(hi-lo)) := by
      refine ⟨?_,by change 2<R;omega,high.2,low.2⟩
      change 2*(s.mem 60-(value 27).eval s.mem)=2*(hi-lo)
      rw [ah,low.1]
    by_cases h : amount v < 2*(hi-lo)
    · obtain ⟨t,c,st,ip,ot,preserve⟩:=stateGo v s gLow room dc loR hiR ⟨base,olderL,olderH,olderD,running⟩ cd al ah
      have actual : BEval R choose s 4 t := .yes ⟨old.2,new.2⟩ (by rw [old.1,new.1];exact h) c
      exact ⟨4,t,le_rfl,actual,by simpa [active,out,h] using st,ip,ot,preserve⟩
    · obtain ⟨t,c,st,ip,ot,preserve⟩:=stateStop v s gLow room (by omega) ⟨base,olderL,olderH,olderD,running⟩ cd
      have actual : BEval R choose s 3 t := .no ⟨old.2,new.2⟩ (by rw [old.1,new.1];omega) c
      exact ⟨3,t,by decide,actual,by simpa [active,out,h] using st,ip,ot,preserve⟩
  · dsimp [stop,cmds,NativeRopePrefix.put,slot,value,Cmd.room,Expr.need]
    decide
  · dsimp [choose,descend,stop,cmds,NativeRopePrefix.put,slot,value,Cmd.room,Expr.need]
    decide
