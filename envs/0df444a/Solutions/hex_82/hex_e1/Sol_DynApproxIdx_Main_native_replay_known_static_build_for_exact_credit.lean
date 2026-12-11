-- Prove2me | solution 1 for DynApproxIdx.Main.native_replay_known_static_build_for_exact_credit
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T23:54:41.890389+00:00
-- url     : https://prove2.me/submissions/a01859f8-2175-4424-8030-37c7261a0281

import Definitions.hex_b1.hex_b3.Def_DynApproxIdx_Main_NativeRunKnownStaticBuild
import Theorems.hex_d3.hex_3b.Thm_DynApproxIdx_Main_native_resume_exact_static_source_trace
import Theorems.hex_f5.hex_bf.Thm_DynApproxIdx_Main_native_run_static_build_quantum

open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.NativeRunKnownStaticBuild DynApproxIdx.Main.NativeSharedBuildStep
open DynApproxIdx.Main.NativeBuildSourceTrace (Encodes Represents)
open DynApproxIdx.Main.NativeRunBuildQuantum (Contract Trace Stable Hop block ticks)
open DynApproxIdx.Main.NativeSavedWordFrame (slot)

private theorem consecutive {w : ℕ} (P : Program) (η : ℕ → BitVec w) (s : Config w) (i j : ℕ) :
    run P η s (i+j)=run P η (run P η s i) j := by
  rw [Nat.add_comm i j,run,Function.iterate_add_apply]
  rfl

private theorem nextState {w f : ℕ} {P : Program} {ops : List NativeSharedBuildStep.Op}
    {η : ℕ → BitVec w} {s : Config w} {u d : State w}
    (floor : 128 ≤ f) (codes : Encodes P ops) (before : Represents f u s) (hop : Hop f ops u d) :
    Represents f d (step P η s) := by
  have trace : Trace f ops 1 u d := .more hop (.zero ⟨rfl,rfl,fun _ _=>rfl⟩)
  exact (native_resume_exact_static_source_trace w f 1 P ops η u d s floor codes trace before).1

private theorem lifted {w f steps : ℕ} {Q : Program} {ops : List NativeSharedBuildStep.Op}
    {η : ℕ → BitVec w} {s : Config w} (source : Source f steps Q ops η s) :
    let I : State w → Prop := fun u=>(u.mem 63).toNat=f ∧ ∃ j ≤ steps,Represents f u (run Q η s j)
    Contract f ops I := by
  intro I
  have prior (j : ℕ) (lo : j ≤ steps) : (run Q η s j).pc ≤ ops.length := by
    rcases lo.eq_or_lt with rfl|h
    · exact source.final.le
    · exact (source.earlier _ h).le
  have beforeJob (j : ℕ) (lo : j ≤ steps) (u : State w) (rep : Represents f u (run Q η s j))
      (o : NativeSharedBuildStep.Op) (here : ops[(u.mem f).toNat]?=some o) : j<steps := by
    have pc := rep.1
    change (u.mem f).toNat=(run Q η s j).pc at pc
    rw [pc] at here
    by_contra! h
    have same : j=steps := by omega
    rw [same,source.final,List.getElem?_eq_none (by omega)] at here
    contradiction
  refine ⟨source.frame,source.ceiling,?_,?_,?_,?_⟩
  · intro u d stable h
    obtain ⟨frm,j,range,link⟩:=h
    have same (i : ℕ) : image f d i=image f u i := by
      unfold image
      apply stable.2.2
      right
      have low := source.frame.1
      unfold mapped slot
      split <;> omega
    exact ⟨(congrArg BitVec.toNat (stable.2.2 _ (.inl rfl))).trans frm,j,range,
      (congrArg BitVec.toNat (stable.2.2 _ (.inr source.frame.1))).trans link.1,
      fun i hi=>(link.2 i hi).trans (same i).symm⟩
  · intro u h
    obtain ⟨frm,j,range,rel⟩:=h
    exact ⟨frm,rel.1.trans_le (prior j range)⟩
  · intro u o h instr
    obtain ⟨frm,j,range,rep⟩:=h
    have running := beforeJob j range u rep o instr
    have pc : (u.mem f).toNat=(run Q η s j).pc := rep.1
    have atSource : ops[(run Q η s j).pc]?=some o := by rwa [pc] at instr
    obtain ⟨loc,targets,heap⟩:=source.ready j running o atSource
    have index := source.earlier j running
    have width := source.ceiling
    refine ⟨⟨source.frame.1,source.frame.2,frm⟩,loc,⟨by omega,targets⟩,?_⟩
    intro r ind
    have index : r<128 := by
      cases o <;> simp [NativeSharedBuildStep.Op.indirect] at ind
      all_goals subst r;exact loc _ (by simp [NativeSharedBuildStep.Op.regs])
    rw [←rep.2 r (.inl index)]
    exact heap r ind
  · intro u d o h instr summary
    obtain ⟨frm,j,range,rep⟩:=h
    have running := beforeJob j range u rep o instr
    have pc : (u.mem f).toNat=(run Q η s j).pc := rep.1
    have atSource : ops[(run Q η s j).pc]?=some o := by rwa [pc] at instr
    obtain ⟨loc,targets,heap⟩:=source.ready j running o atSource
    have safe (r : ℕ) (ind : o.indirect=some r) : accessible f (image f u r).toNat := by
      have index : r<128 := by
        cases o <;> simp [NativeSharedBuildStep.Op.indirect] at ind
        all_goals subst r;exact loc _ (by simp [NativeSharedBuildStep.Op.regs])
      rw [←rep.2 r (.inl index)]
      exact heap r ind
    have hop : Hop f ops u d := ⟨o,instr,loc,safe,summary.1,summary.2.2.1,summary.2.2.2.1,summary.2.2.2.2.1⟩
    refine ⟨summary.2.1,j+1,by omega,?_⟩
    rw [consecutive]
    exact nextState source.frame.1 source.codes rep hop

private theorem progressLimit {w f steps started n : ℕ} {Q : Program} {ops : List NativeSharedBuildStep.Op}
    {η : ℕ → BitVec w} {s : Config w} {u d : State w}
    (source : Source f steps Q ops η s) (startedFit : started ≤ steps)
    (path : Trace f ops n u d) (rep : Represents f u (run Q η s started)) : started+n ≤ steps := by
  induction path generalizing started with
  | zero _ => simpa
  | @more u v d n hop tail ih =>
    have active : started<steps := by
      by_contra! eq
      have same : started=steps := by omega
      obtain ⟨o,fetch,_,_,_,_,_,_⟩:=hop
      have fin : (u.mem f).toNat=ops.length := rep.1.trans (by rw [same,source.final])
      rw [fin,List.getElem?_eq_none (by omega)] at fetch
      contradiction
    have next : Represents f v (run Q η s (started+1)) := by
      rw [consecutive]
      exact nextState source.frame.1 source.codes rep hop
    have total := ih (started:=started+1) (by omega) next
    omega

theorem solution : NativeRunKnownStaticBuild.Spec := by
  intro w f steps progress credit pc Q P ops η ω s c input fit repr pointer wide ctr entry placed
  let I : State w → Prop := fun u=>(u.mem 63).toNat=f ∧ ∃ j ≤ steps,Represents f u (run Q η s j)
  obtain ⟨cost,used,bound,leave,condition,early,coins⟩:=
    native_run_static_build_quantum w f credit pc ops I P ω c (lifted input)
      ⟨pointer,progress,fit,repr⟩ wide ctr entry placed
  obtain ⟨spent,left,done,inv,trace⟩:=condition
  let d:=run P ω c cost
  have limit := progressLimit input fit trace repr
  have final := (native_resume_exact_static_source_trace w f used Q ops η (view c) (view d) (run Q η s progress)
    input.frame.1 input.codes trace repr).1
  rw [←consecutive] at final
  have bill : used=min credit (steps-progress) := by
    rcases done with complete|creditUsed
    · have eq : progress+used=steps := by
        by_contra! neq
        have earlier := input.earlier (progress+used) (by omega)
        have atEnd := final.1
        change (d.mem f).toNat=(run Q η s (progress+used)).pc at atEnd
        change (d.mem f).toNat=ops.length at complete
        rw [atEnd] at complete
        omega
      omega
    · omega
  exact ⟨cost,bound,leave,bill ▸ left,bill ▸ final,inv.1,early,coins⟩
