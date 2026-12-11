-- Prove2me | solution 1 for DynApproxIdx.Main.native_step_edit_directory_with_dictionary_origin
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T12:46:46.789125+00:00
-- url     : https://prove2.me/submissions/701028a0-c1a5-4e4f-91e9-0d4bd1158162

import Definitions.hex_e1.hex_e4.Def_DynApproxIdx_Main_NativeEditDirectoryStepOrigin
import Theorems.hex_88.hex_0d.Thm_DynApproxIdx_Main_native_select_current_edit_pass
import Theorems.hex_d6.hex_a7.Thm_DynApproxIdx_Main_native_layout_fixed_scale_edit_directory
import Theorems.hex_59.hex_bd.Thm_DynApproxIdx_Main_native_execute_edit_layer_with_dictionary_origin
open DynBrooks DynApproxIdx.Main RangeTree.RAM TemporarySideJournal FixedScaleController DirectoryParseRepair NativeExecuteEditLayer
open NativePermanentSideArguments NativeLazyParseSide NativeEditDirectoryStep
set_option maxHeartbeats 4200000
set_option maxRecDepth 15000
private theorem splitTime {w : ℕ} (P : Program) (ω : ℕ→BitVec w) (c : Config w) (n m : ℕ) :
    run P ω c (n+m)=run P ω (run P ω c n) m := by
  rw [Nat.add_comm n m,run,Function.iterate_add_apply];rfl
private def Progress {w : ℕ} (P : Program) (ω : ℕ→BitVec w) (s : Config w) (n slack : ℕ) :=
  (∀j<n,¬IsCompleted P (run P ω s j)) ∧ ∀j ≤ n,usedCells (run P ω s j) ≤ usedCells s+↑n+↑slack

private theorem join {w : ℕ} (P : Program) (ω : ℕ→BitVec w) (s : Config w) (n m x y : ℕ)
    (a : Progress P ω s n x) (b : Progress P ω (run P ω s n) m y) :
    Progress P ω s (n+m) (x+y) := by
  refine ⟨?_,?_⟩
  · intro j hj
    by_cases small:j<n
    · exact a.1 _ small
    rw [show j=n+(j-n) by omega,splitTime]
    exact b.1 _ (by omega)
  · intro j hj
    by_cases small:j ≤ n
    · have h1 : (↑n:ℕ∞) ≤ ↑(n+m) := by exact_mod_cast (show n ≤ n+m by omega)
      have h2 : (↑x:ℕ∞) ≤ ↑(x+y) := by exact_mod_cast (show x ≤ x+y by omega)
      exact (a.2 _ small).trans (add_le_add (add_le_add le_rfl h1) h2)
    rw [show j=n+(j-n) by omega,splitTime]
    calc
      _ ≤ usedCells (run P ω s n)+↑m+↑y := b.2 _ (by omega)
      _ ≤ usedCells s+↑n+↑x+↑m+↑y := add_le_add (add_le_add (a.2 _ le_rfl) le_rfl) le_rfl
      _ = _ := by push_cast;abel

private theorem stepOn {w : ℕ} (P : Program) (ω : ℕ→BitVec w) (s : Config w) (n : ℕ) :
    run P ω s (n+1)=DynBrooks.step P ω (run P ω s n) := Function.iterate_succ_apply' ..

theorem solution : NativeEditDirectoryStepOrigin.Spec := by
  intro σ w N base pc p W cache P ω c ready here entry
  let a:=p.current
  let half:=NativeEditDirectoryWalk.halfAt pc
  let runs:=NativeEditDirectoryWalk.runsAt pc
  let exit:=NativeEditDirectoryWalk.exitAt pc
  obtain ⟨sel,runCode,runBack,halfCode,halfBack,_⟩:=native_layout_fixed_scale_edit_directory pc P here
  obtain ⟨guard,live,tag,body⟩:=ready
  obtain ⟨wide,dLo,dHi,jFit,hFit,jCap,hCap,dir,lim,idx,read,w0,w1⟩:=guard
  obtain ⟨n,nt,point,frame,di,doo,alive,peak⟩:=native_select_current_edit_pass σ w pc half runs exit a.table a.pass a.layers a.row P ω c
    wide dLo dHi jFit hFit jCap hCap dir lim idx read w0 w1 sel entry
  let s:=run P ω c n
  have coin : s.coinPos=c.coinPos := (peak n le_rfl).1
  have atBody : s.pc=bodyAt pc p.op := by
    refine point.trans ?_
    change a.pass<a.layers at live
    change a.row.half=halfMode p.op at tag
    cases h:p.op <;> simp only [NativeSelectEditPass.destination,live,if_pos,tag,h,halfMode,bodyAt,if_true,if_false] <;> rfl
  have bodyCode : At P (bodyAt pc p.op) (NativeExecuteEditLayer.code (bodyAt pc p.op) p.op) := by
    cases h:p.op with
    | runs => exact runCode
    | half S => exact halfCode S
  have back : P[NativeExecuteEditLayer.endAt (bodyAt pc p.op) p.op]?=some (.jmp pc) := by
    cases h:p.op with
    | runs => exact runBack
    | half S => exact halfBack S
  obtain ⟨bk,pr,fin⟩:=body s frame coin
  obtain ⟨m,wo,wn,words,root,so,sn,L',L'',u,v,start,beforeCommit,commitOut,done,out,memFrame,dict⟩:=native_execute_edit_layer_with_dictionary_origin σ w N base (bodyAt pc p.op) p W cache P ω s
    bk pr fin bodyCode atBody
  let q:=run P ω s m
  let d:Config w:={q with pc:=pc}
  have exactOut:=out
  obtain ⟨_,_,_,finish,coins,cache',row,matched,pas,heap,dir,depth,cut,rem,array,count,ctrl,rows,ob,nb,wb,ui,uo,mopen,mpeak⟩:=out
  have jump : P[q.pc]?=some (.jmp pc) := by rw [finish];exact back
  have step_ : DynBrooks.step P ω q=d := by rw [DynBrooks.step,jump]
  have unblocked : ¬IsCompleted P q := by
    rintro ⟨⟨i,hi⟩,_⟩
    rw [jump] at hi
    cases hi
  have reach : run P ω c (n+m+1)=d := by
    rw [stepOn P ω c (n+m),splitTime]
    exact step_
  let slack:=7*((p.relay so sn L' L'').oldIDs.length+(p.relay so sn L' L'').newIDs.length)
  have p1 : Progress P ω c n 0 := ⟨alive,fun k hi=>by simpa using (peak k hi).2⟩
  have p2 : Progress P ω s m slack := ⟨mopen,mpeak⟩
  have full := join P ω c n m 0 slack p1 p2
  refine ⟨n,m,wo,wn,words,root,so,sn,L',L'',u,v,start,beforeCommit,commitOut,done,nt,coin,frame,exactOut,memFrame,dict,reach,?_,?_,?_,?_⟩
  · rw [reach];exact ui.trans di
  · rw [reach];exact uo.trans doo
  · intro j hi
    by_cases last:j=n+m
    · rw [last,splitTime];exact unblocked
    · exact full.1 _ (by omega)
  · intro j hi
    have bound : (↑(n+m):ℕ∞) ≤ ↑(n+m+1) := by exact_mod_cast (show n+m≤n+m+1 by omega)
    have big : usedCells c+↑(n+m)+↑(0+slack) ≤ usedCells c+↑(n+m+1)+↑slack := by
      simp only [Nat.zero_add];exact add_le_add (add_le_add le_rfl bound) le_rfl
    by_cases old:j≤n+m
    · exact (full.2 j old).trans big
    have eq : j=n+m+1 := by omega
    rw [eq,reach]
    have prev:=full.2 (n+m) le_rfl
    rw [splitTime P ω c n m] at prev
    exact prev.trans big
