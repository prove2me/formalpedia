-- Prove2me | solution 1 for DynApproxIdx.Main.native_step_substring_directory
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T17:49:48.076164+00:00
-- url     : https://prove2.me/submissions/98fe10c8-f4c1-4a5f-b530-9236049d203a

import Definitions.hex_1a.hex_50.Def_DynApproxIdx_Main_NativeFringeDirectoryWalk
import Theorems.hex_65.hex_0d.Thm_DynApproxIdx_Main_native_prepare_substring_directory_layer
import Theorems.hex_89.hex_08.Thm_DynApproxIdx_Main_native_advance_substring_layer_and_widths
open DynApproxIdx.Main RangeTree.RAM SignatureArena NativeOrderedLookup NativeParseInfo NativeNumericFormation
open NativeFringeLayerController NativeFringeDirectoryWalk NativeSubstringArmExecution
open NativeFragmentSplit NativeFragmentEndpoint SubstringFringeView
open RangeTree.RAM.Expr (reg)
set_option maxHeartbeats 3200000
set_option maxRecDepth 14000
open NativeInternedParsePass NativeNumericBatch NativeOrderedLookup SignatureArena
private def V (R : ℕ) (s : NatState) (e : Expr) (x : ℕ) := e.small R s.mem ∧ e.eval s.mem=x
private theorem putEq (s : NatState) (r v j : ℕ) (h:j≠r) : (s.put r v).mem j=s.mem j := by simp [NatState.put,Function.update_of_ne h]
private theorem cell' {R ptr off n r : ℕ} (s : NatState) (pr : s.mem r=ptr) (sm:r<64) (lo:128 ≤ ptr) (cap:ptr+off<R)
    (value:s.mem (ptr+off)=n) (fit:n<R) : V R s (cell r off) n := by
  have eq:(cell r off).eval s.mem=n := by simpa [cell,pointer,Expr.eval,Op.nat,pr] using value
  exact ⟨⟨⟨⟨Or.inl sm,pr.trans_lt (by omega)⟩,by change off<R;omega⟩,Or.inr (by change 128 ≤ s.mem r+off;omega),eq.trans_lt fit⟩,eq⟩

private theorem firstAll {P : Invocation → Prop} (w : Work) (h : w.all P) : P w.first := by
  cases w with | one => exact h | two => exact h.1

private theorem quiet {i : ℕ} (hi:128 ≤ i) : i∉NativeFringeLayerController.touched := by
  unfold NativeFringeLayerController.touched NativeFragmentSplit.scratch NativeFragmentEndpoint.scratch NativeContextRead.scratch
    NativeSubstringArmExecution.changed NativeSubstringCompression.used registers fillRegs internRegs spliceRegisters splitRegisters joinWorkRegs
  simp [loaderPairs];omega

theorem solution : NativeFringeDirectoryWalk.SingleSpec := by
  refine ⟨?_,?_⟩
  · intro R C p a j s entry
    have e:=entry
    obtain ⟨⟨⟨p23,p63,endHere,outHere⟩,leftCount,rightCount,first,stop⟩,
      tags,tagFits,pNext,cap,hlo,dir,olo,oc,lp,rp,⟨lf,rf,ln,rn,vf,vs⟩,mode,headEq,outEq,eligible⟩:=e
    have pLo : 128 ≤ p := by omega
    have hCap : C.header+13<R := by omega
    obtain ⟨u,prep,prepared,ui,uo,pframe⟩:=native_prepare_substring_directory_layer.1 R p C.header C.stop C.out a
      j.lp j.view.left.length j.rp j.view.right.length j.view.first j.view.stop s
      pLo (by omega) hlo hCap olo oc p23 p63 endHere outHere lp leftCount rp rightCount first stop tags tagFits lf ln rf rn vf vs
    have valid:=eligible u prepared pframe
    have pre:=valid
    obtain ⟨ready,_,wbLo,heap,wbCap,_⟩:=pre
    obtain ⟨qlo,qout,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,all⟩:=ready
    let f:=j.work.first
    obtain ⟨data,lastQ,hdrSep,_⟩:=firstAll _ all
    change DataReady f R u at data
    obtain ⟨_,_,_,_,_,_,_,_,tl,hl,hc,_,_,_,_,space,_⟩:=data
    change f.header=C.header at headEq
    change f.job.last≤j.q at lastQ
    change f.header+11≤j.q ∨ j.out+19≤f.header at hdrSep
    change f.job.top+j.work.space≤C.width at heap
    change C.width+NativeFringeLayerWidthStep.high j≤f.job.plan.dst at wbCap
    obtain ⟨cost,w,z,L,t,l,r,output⟩:=native_advance_substring_layer_and_widths.1 R C.width j u valid
    have keepOutput:=output
    obtain ⟨kt,wt,tr,outs,widths,lcap,pos1,pos2,spell,fringe,sorted,bounded,zi,zo,frame⟩:=output
    change L.length≤NativeFringeLayerWidthStep.high j at lcap
    change ∀i,i∉NativeFringeLayerWidthStep.touched → (i<j.q+10 ∨ j.q+19 ≤ i) →
      (i<j.out ∨ j.out+19 ≤ i) → (i<f.job.top ∨ f.job.top+w ≤ i) → (i<f.job.plan.dst ∨ f.job.last ≤ i) →
      (i<f.header+3 ∨ f.header+11 ≤ i) → (i < C.width ∨ C.width+L.length ≤ i) → z.mem i=u.mem i at frame
    have tagHere : u.mem p=NativeFringeDirectory.tag a.mode := by
      exact (pframe _ (by simp [NativeFringeDirectory.changed,NativeFringeDirectory.loads];omega) (by omega) (by omega) (by omega)).trans (tags 0 (by change 0<8;decide))
    have tagBound : NativeFringeDirectory.tag a.mode<R := tagFits _ (by simp [NativeFringeDirectory.Row.words])
    have tv:=cell' (off:=0) (R:=R) u prepared.1 (by decide) pLo (by omega)
      (by simpa using tagHere) tagBound
    have selected : BEval R choose u (1+cost) z := by
      rw [←mode] at tr
      cases h:a.mode
      · rw [h] at tr
        apply Executes.no ⟨by change 0<R;omega,tv.1⟩ ?_ tr
        change (cell 23 0).eval u.mem ≤ 0
        rw [tv.2,h];decide
      · rw [h] at tr
        apply Executes.yes ⟨by change 0<R;omega,tv.1⟩ ?_ tr
        change 0 < (cell 23 0).eval u.mem
        rw [tv.2,h];decide
    have keepSmall (i : ℕ) (tiny:i<64) (clear:i∉NativeFringeLayerWidthStep.touched) :=
      frame i clear (.inl (by omega)) (.inl (by omega)) (.inl (by omega)) (.inl (by omega)) (.inl (by omega)) (.inl (by omega))
    have z23 := (keepSmall 23 (by decide) (by decide)).trans prepared.1
    have z63 := (keepSmall 63 (by decide) (by decide)).trans prepared.2.1
    have clearHigh (i : ℕ) (lo:128 ≤ i) : i∉NativeFringeLayerWidthStep.touched := by
      apply Finset.notMem_union.mpr
      exact ⟨quiet lo,by simp [NativeRefreshFringeWidths.touched];omega⟩
    have keepTail (a : ℕ) (small:11≤a) (large:a≤12) : z.mem (C.header+a)=u.mem (C.header+a) :=
      frame _ (clearHigh _ (by omega)) (by omega) (by omega) (.inr (by omega)) (.inr (by omega)) (.inr (by omega)) (.inr (by omega))
    let d:=z.put 23 (p+8)
    have act : BEval R advanceCursor z 1 d := by
      change BEval _ _ _ _ (z.put 23 (p+8));rw [←z23]
      exact .set ⟨⟨Or.inl (by decide),by omega⟩,by change 8<R;omega⟩
    have eq (i : ℕ) (h:i≠23) : d.mem i=z.mem i := putEq _ _ _ _ h
    obtain ⟨_,_,_,_,_,_,_,left,_,right,_⟩:=outs
    have state : Header C (p+8) j.next d := by
      refine ⟨⟨by simp [d,NatState.put],(eq _ (by decide)).trans z63,
        (eq _ (by omega)).trans ((keepTail 11 (by decide) (by decide)).trans prepared.2.2.1),
        (eq _ (by omega)).trans ((keepTail 12 (by decide) (by decide)).trans prepared.2.2.2.1)⟩,?_,?_,?_,?_⟩
      · rw [eq _ (by omega),←headEq];exact left
      · rw [eq _ (by omega),←headEq];exact right
      · rw [eq _ (by omega),←outEq];exact pos1
      · rw [eq _ (by omega),←outEq];exact pos2
    refine ⟨17+((1+cost)+1),d,?_,.seq prep (.seq selected act),u,z,cost,w,L,t,l,r,prepared,pframe,keepOutput,state,rfl,zi.trans ui,zo.trans uo⟩
    unfold Charge;omega
  · refine ⟨native_prepare_substring_directory_layer.2,⟨?_,native_advance_substring_layer_and_widths.2 .pairs,native_advance_substring_layer_and_widths.2 .runs⟩,?_⟩
    all_goals dsimp [advanceCursor,cell,pointer,Cmd.room,Expr.need];repeat' apply And.intro;all_goals decide
