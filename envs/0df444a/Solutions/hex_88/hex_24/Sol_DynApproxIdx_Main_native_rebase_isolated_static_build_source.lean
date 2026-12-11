-- Prove2me | solution 1 for DynApproxIdx.Main.native_rebase_isolated_static_build_source
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T00:44:19.096919+00:00
-- url     : https://prove2.me/submissions/15d8e8ab-a8fc-4fba-8852-98a8c3588f66

import Definitions.hex_ea.hex_ed.Def_DynApproxIdx_Main_NativeIsolatedStaticSource

open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.NativeIsolatedStaticSource
open DynApproxIdx.Main.NativeSharedBuildStep (decode accessible visible image mapped Arithmetic)
open DynApproxIdx.Main.NativeBuildSourceTrace (Represents)
set_option maxHeartbeats 2300000

private def instruction : NativeSharedBuildStep.Op → Instr
  | .one d=>.one d
  | .copy d r=>.bor d r r
  | .arithmetic kind d x y=>(kind.prim d x y).instr
  | .load d p=>.load d p
  | .store p r=>.store p r
  | .branch r j=>.bltz r j
  | .jump j=>.jmp j

private theorem fromDecode {ins : Instr} {o : NativeSharedBuildStep.Op} (h : decode ins=some o) :
    instruction o=ins := by
  cases ins <;> simp [decode] at h
  all_goals try (subst o;rfl)
  rcases h with ⟨rfl,rfl⟩
  rfl

private theorem assignFrame {w j} {s c : Config w} {A : Set ℕ} (x : BitVec w) (inside : live A j) (rel : same A s c) :
    same A (s.assign j x) (c.assign j x) ∧ noChange A c (c.assign j x) := by
  refine ⟨⟨by simp [Config.assign,rel.1],?_⟩,?_⟩
  · intro i hi
    by_cases h : i=j
    · subst i;simp [Config.assign]
    · simp [Config.assign,Function.update_of_ne h,rel.2 i hi]
  · intro i hi
    have ne : i≠j := fun e=>hi (e.symm ▸ inside)
    simp [Config.assign,Function.update_of_ne ne]

private theorem onestep {w : ℕ} {A : Set ℕ} (Q : Program) (η ω : ℕ→BitVec w) (s c : Config w)
    (o : NativeSharedBuildStep.Op) (op : Q[s.pc]?=some (instruction o)) (rel : same A s c)
    (regs : ∀i∈o.regs,i<128) (heap : ∀r,o.indirect=some r → (s.mem r).toNat∈A) :
    let d:=step Q ω c
    same A (step Q η s) d ∧ noChange A c d ∧
      d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos := by
  intro d
  have opC : Q[c.pc]?=some (instruction o) := by rw [←rel.1];exact op
  have get (i : ℕ) (h : i∈o.regs) : s.mem i=c.mem i := rel.2 i (.inl (regs i h))
  have finishAssign (j : ℕ) (x : BitVec w) (inside : live A j)
      (a : step Q η s=s.assign j x) (b : d=c.assign j x) :
      same A (step Q η s) d ∧ noChange A c d ∧ d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos := by
    rw [a,b]
    exact ⟨(assignFrame x inside rel).1,(assignFrame x inside rel).2,rfl,rfl,rfl⟩
  cases o with
  | one j =>
    exact finishAssign j 1 (.inl (regs j (by simp [NativeSharedBuildStep.Op.regs])))
      (by simp [step,op,instruction]) (by simp [d,step,opC,instruction])
  | copy j i =>
    have val := get i (by simp [NativeSharedBuildStep.Op.regs])
    exact finishAssign j (s.mem i) (.inl (regs j (by simp [NativeSharedBuildStep.Op.regs])))
      (by simp [step,op,instruction]) (by simp [d,step,opC,instruction,val])
  | arithmetic kind j x y =>
    have vx := get x (by simp [NativeSharedBuildStep.Op.regs])
    have vy := get y (by simp [NativeSharedBuildStep.Op.regs])
    apply finishAssign j (kind.word (s.mem x) (s.mem y)) (.inl (regs j (by simp [NativeSharedBuildStep.Op.regs])))
    · cases kind <;> simp [step,op,instruction,Arithmetic.prim,Prim.instr,Arithmetic.word]
    · cases kind <;> simp [d,step,opC,instruction,Arithmetic.prim,Prim.instr,Arithmetic.word,vx,vy]
  | load j i =>
    have ptr := get i (by simp [NativeSharedBuildStep.Op.regs])
    have val := rel.2 _ (.inr (heap i rfl))
    apply finishAssign j (s.mem (s.mem i).toNat) (.inl (regs j (by simp [NativeSharedBuildStep.Op.regs])))
    · simp [step,op,instruction]
    · simp [d,step,opC,instruction,←ptr,val]
  | store i r =>
    have ptr := get i (by simp [NativeSharedBuildStep.Op.regs])
    have val := get r (by simp [NativeSharedBuildStep.Op.regs])
    apply finishAssign (s.mem i).toNat (s.mem r) (.inr (heap i rfl))
    · simp [step,op,instruction]
    · simp [d,step,opC,instruction,ptr,val]
  | branch r j =>
    have val := get r (by simp [NativeSharedBuildStep.Op.regs])
    cases bit : (s.mem r).msb
    · have a : step Q η s={s with pc:=s.pc+1} := by simp [step,op,instruction,bit]
      have b : d={c with pc:=c.pc+1} := by simp [d,step,opC,instruction,←val,bit]
      rw [a,b]
      exact ⟨⟨congrArg (·+1) rel.1,rel.2⟩,fun _ _=>rfl,rfl,rfl,rfl⟩
    · have a : step Q η s={s with pc:=j} := by simp [step,op,instruction,bit]
      have b : d={c with pc:=j} := by simp [d,step,opC,instruction,←val,bit]
      rw [a,b]
      exact ⟨⟨rfl,rel.2⟩,fun _ _=>rfl,rfl,rfl,rfl⟩
  | jump j =>
    have a : step Q η s={s with pc:=j} := by simp [step,op,instruction]
    have b : d={c with pc:=j} := by simp [d,step,opC,instruction]
    rw [a,b]
    exact ⟨⟨rfl,rel.2⟩,fun _ _=>rfl,rfl,rfl,rfl⟩

private theorem oneTime {w : ℕ} (P : Program) (η : ℕ → BitVec w) (s : Config w) (i : ℕ) :
    run P η s (i+1)=step P η (run P η s i) := by
  rw [run,Function.iterate_succ_apply']
  rfl

theorem solution : NativeIsolatedStaticSource.Frame ∧ NativeIsolatedStaticSource.Rebase := by
  have trace : NativeIsolatedStaticSource.Frame := by
    intro w f steps A Q ops η ω s c ok initial j hi
    induction j with
    | zero => exact ⟨initial,fun _ _=>rfl,rfl,rfl,rfl⟩
    | succ j ih =>
      have lower : j<steps := by omega
      obtain ⟨ag,kept,si,so,sc⟩:=ih (by omega)
      have search := ok.source.earlier j lower
      let o:=ops[(run Q η s j).pc]
      have fetch : ops[(run Q η s j).pc]?=some o := List.getElem?_eq_some_iff.mpr ⟨search,rfl⟩
      obtain ⟨op,present,decoded⟩:=ok.source.codes _ o fetch
      have prog : Q[(run Q η s j).pc]?=some (instruction o) := by rw [fromDecode decoded];exact present
      obtain ⟨ag',kept',i',o',c'⟩:=onestep Q η ω (run Q η s j) (run Q ω c j) o prog ag
        (ok.source.ready j lower o fetch).1 (ok.owned j lower o fetch)
      rw [oneTime,oneTime]
      exact ⟨ag',fun i h=>(kept' i h).trans (kept i h),i'.trans si,o'.trans so,c'.trans sc⟩
  refine ⟨trace,?_⟩
  intro w f steps progress A Q ops η s u ok hProgress rep c
  classical
  have origin : same A s c := ⟨rfl,fun i h=>by simp [c,withAmbient,h]⟩
  have outside : ∀i,¬live A i → c.mem i=u.mem i := fun i h=>by simp [c,withAmbient,h]
  have result (j : ℕ) (h : j ≤ steps) := trace w f steps A Q ops η η s c ok origin j h
  have atDone := (result steps le_rfl).1.1
  refine ⟨⟨⟨ok.source.frame,ok.source.ceiling,ok.source.codes,atDone.symm.trans ok.source.final,?_,?_⟩,?_⟩,?_⟩
  · intro j hj
    rw [←(result j hj.le).1.1]
    exact ok.source.earlier j hj
  · intro j hj o here
    have r := (result j hj.le).1
    rw [←r.1] at here
    obtain ⟨rr,jumps,access⟩:=ok.source.ready j hj o here
    refine ⟨rr,jumps,fun i hi=>?_⟩
    have elem : i∈o.regs := by cases o <;> simp_all [NativeSharedBuildStep.Op.indirect,NativeSharedBuildStep.Op.regs]
    rw [←r.2 i (.inl (rr i elem))]
    exact access i hi
  · intro j hj o here i hi
    have r := (result j hj.le).1
    rw [←r.1] at here
    have elem : i∈o.regs := by cases o <;> simp_all [NativeSharedBuildStep.Op.indirect,NativeSharedBuildStep.Op.regs]
    rw [←r.2 i (.inl ((ok.source.ready j hj o here).1 i elem))]
    exact ok.owned j hj o here i hi
  · obtain ⟨ag,kept,_,_,_⟩:=result progress hProgress
    refine ⟨rep.1.trans ag.1,?_⟩
    intro i vis
    by_cases inOwn : live A i
    · exact (ag.2 i inOwn).symm.trans (rep.2 i vis inOwn)
    · have high : ¬i<128 := fun l=>inOwn (.inl l)
      exact (kept i inOwn).trans ((outside i inOwn).trans (by simp [image,mapped,high]))
