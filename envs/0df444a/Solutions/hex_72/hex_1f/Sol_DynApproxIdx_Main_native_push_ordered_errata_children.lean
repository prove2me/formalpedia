-- Prove2me | solution 1 for DynApproxIdx.Main.native_push_ordered_errata_children
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T20:43:14.072518+00:00
-- url     : https://prove2.me/submissions/2570c84a-e985-4f31-96f4-bb3092a3553f

import Definitions.hex_88.hex_0f.Def_DynApproxIdx_Main_NativeErrataPushChildren
import Theorems.hex_69.hex_fc.Thm_DynApproxIdx_Main_native_deterministic_execution
import Theorems.hex_30.hex_cf.Thm_DynApproxIdx_Main_native_read_last_errata_child
import Theorems.hex_5b.hex_8a.Thm_DynApproxIdx_Main_native_read_write_resident_errata_task_stack
import Theorems.hex_ad.hex_8f.Thm_DynApproxIdx_Main_native_push_pop_errata_catalog_tasks

open DynApproxIdx.Main DynApproxIdx.Main.NativeErrataPushChildren DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.NativeErrataTaskStackIO (slot layout push)
open DynApproxIdx.Main.NativeErrataResidentTaskStack (Resident descriptor Stored)
set_option maxHeartbeats 1500000

private theorem loopGuard {R n : ℕ} (u : NatState) (top : u.mem 60=n) (fit : n < R) (pos : 0 < R) :
    (0 : Expr).small R u.mem ∧ (reg 60).small R u.mem := ⟨pos,Or.inl (by decide),top.symm ▸ fit⟩

private theorem readFrame {u v : NatState} (frame : ∀j,j∉NativeErrataLastChild.scratch → v.mem j=u.mem j) :
    ∀j,128 ≤ j → v.mem j=u.mem j := by
  intro j hj
  apply frame
  simp [NativeErrataLastChild.scratch]
  omega

theorem solution : NativeErrataPushChildren.Spec := by
  constructor
  · intro R base queue frame children
    induction children using List.reverseRecOn with
    | nil =>
      intro stack s lo qlo qfit bfit ffit apart regs ptr top data old vals
      have big : 0 < R := by have : queue < R := qfit;omega
      have test : (reg 60).eval s.mem ≤ (0 : Expr).eval s.mem := by change s.mem 60 ≤ 0;rw [top];decide
      exact ⟨s,.stop (loopGuard s top big big) test,regs,old,top,ptr,rfl,rfl,fun _ _ _=>rfl⟩
    | append_singleton before x ih =>
      intro stack s lo qlo qfit bfit ffit apart regs ptr top data old vals
      have size : (before++[x]).length=before.length+1 := by simp
      let n:=before.length
      have now : s.mem 60=n+1 := top.trans size
      have qFit : slot queue (n+1) < R := by rwa [size] at qfit
      have total : slot base (n+1+stack.length) < R := by rwa [size] at bfit
      have disjoint : slot base (n+1+stack.length) ≤ queue ∨ slot queue (n+1) ≤ base := by rwa [size] at apart
      have row : (before++[x])[n]?=some x := by rw [List.getElem?_append_right (by simp [n])];simp [n]
      have xWords := vals x (by simp)
      obtain ⟨u,fetch,count,baseU,fields,ui,uo,heapU⟩:=native_read_last_errata_child.1 R queue n frame (descriptor x) s
        qlo qFit ffit ptr now regs.2.2 (data n x row) xWords
      have fromU (j : ℕ) (hj : 128 ≤ j) : u.mem j=s.mem j := readFrame heapU j hj
      have regsU : layout base stack.length frame u :=
        ⟨(heapU 59 (by decide)).trans regs.1,(heapU 61 (by decide)).trans regs.2.1,baseU⟩
      have oldU : Stored base u stack := by
        intro i y atRow j jb
        exact (fromU _ (by unfold slot;omega)).trans (old i y atRow j jb)
      have pushFit : slot base (x::stack).length < R := by unfold slot at total ⊢;simp;omega
      obtain ⟨v,pushed,regsV,stored,vi,vo,heapV⟩:=native_read_write_resident_errata_task_stack.2 R base frame
        x stack u regsU lo pushFit ffit oldU fields xWords
      obtain ⟨alt,altRun,_,_,_,_,altFrame⟩:=native_push_pop_errata_catalog_tasks.2.1 R base stack.length frame
        (descriptor x) u regsU lo pushFit ffit fields xWords
      have eq := (native_deterministic_execution R push u v alt 10 10 pushed altRun).2
      have nonHeap (j : ℕ) (lt : j < 128) (ne61 : j≠61) (ne62 : j≠62) : v.mem j=u.mem j := by
        rw [eq]
        exact altFrame j ne61 ne62 (Or.inl (by unfold slot;omega))
      have v60 := (nonHeap 60 (by decide) (by decide) (by decide)).trans count
      have v58 := (nonHeap 58 (by decide) (by decide) (by decide)).trans ((heapU 58 (by decide)).trans ptr)
      have queueV : QueueAt queue v before := by
        intro i y atY j jb
        have less : i < n := (List.getElem?_eq_some_iff.mp atY).choose
        have jFit : j < 6 := jb
        have range : queue ≤ slot queue i+j ∧ slot queue i+j < slot queue (n+1) := by unfold slot;omega
        have outside : slot queue i+j < slot base stack.length ∨ slot base (x::stack).length ≤ slot queue i+j := by
          unfold slot at *
          simp only [List.length_cons]
          omega
        have yPending : (before++[x])[i]?=some y := by rwa [List.getElem?_append_left less]
        exact (heapV _ (by omega) outside).trans ((fromU _ (by omega)).trans (data i y yPending j jb))
      have readsFit : slot queue before.length < R := by unfold slot at qFit ⊢;omega
      have futureFit : slot base (before.length+(x::stack).length) < R := by unfold slot at total ⊢;simp;omega
      have futureApart : slot base (before.length+(x::stack).length) ≤ queue ∨ slot queue before.length ≤ base := by
        unfold slot at disjoint ⊢
        simp only [List.length_cons]
        omega
      obtain ⟨d,complete,regsD,result,d60,d58,di,doo,heapD⟩:=ih (x::stack) v lo qlo readsFit futureFit ffit
        futureApart regsV v58 v60 queueV stored (fun y hy=>vals y (List.mem_append_left _ hy))
      have test : (0 : Expr).eval s.mem < (reg 60).eval s.mem := by change 0 < s.mem 60;omega
      have start : BEval R program s (1+(10+10)+(21*before.length+1)) d :=
        .more (loopGuard s now (by unfold slot at qFit;omega) (by unfold slot at qFit;omega)) test (.seq fetch pushed) complete
      have time : 1+(10+10)+(21*before.length+1)=21*(before++[x]).length+1 := by rw [size];omega
      refine ⟨d,time ▸ start,by simpa [List.append_assoc] using regsD,by simpa [List.append_assoc] using result,
        d60,d58,di.trans (vi.trans ui),doo.trans (vo.trans uo),?_⟩
      intro j lower outside
      have offStep : j < slot base stack.length ∨ slot base (x::stack).length ≤ j := by
        rw [size] at outside
        unfold slot at outside ⊢
        simp only [List.length_cons]
        omega
      have offRest : j < slot base (x::stack).length ∨ slot base (before.length+(x::stack).length) ≤ j := by
        rw [size] at outside
        unfold slot at outside ⊢
        simp only [List.length_cons]
        omega
      exact (heapD j lower offRest).trans ((heapV j lower offStep).trans (fromU j lower))
  · exact ⟨by decide,native_read_last_errata_child.2,native_push_pop_errata_catalog_tasks.2.2.2⟩
