-- Prove2me | solution 1 for DynApproxIdx.Main.native_preserve_journal_across_substring_run_layer
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T18:13:20.897964+00:00
-- url     : https://prove2.me/submissions/df794544-5111-4a70-9a12-0b264babe317

import Definitions.hex_32.hex_21.Def_DynApproxIdx_Main_NativeRunJournaledLayer
import Theorems.hex_89.hex_08.Thm_DynApproxIdx_Main_native_advance_substring_layer_and_widths
open DynBrooks DynApproxIdx.Main RangeTree.RAM SignatureArena NativeNumericFormation NativeNumericBatch
open NativeParseInfo NativeSubstringCompression NativeFringeLayerController NativeSubstringArmExecution SubstringFringeView NativeFragmentEndpoint NativeRunJournaledLayer
open RangeTree.RAM.Expr (reg)
set_option maxHeartbeats 4200000
set_option maxRecDepth 15000

private theorem putEq (s : NatState) (r v i : ℕ) (neq : i≠r) : (s.put r v).mem i=s.mem i := by
  simp [NatState.put,Function.update_of_ne neq]

private theorem firstAll {P : Invocation→Prop} (w : Work) (proof : w.all P) : P w.first := by
  cases w with | one => exact proof | two => exact proof.1

private theorem quiet {i : ℕ} (hi:128 ≤ i) : i∉NativeFringeLayerWidthStep.touched := by
  have regs : ∀j∈NativeFringeLayerWidthStep.touched,j<64 := by decide
  intro h;have r:=regs i h;omega

theorem solution : NativeRunJournaledLayer.Spec := by
  refine ⟨?_,?_⟩
  · intro R wb j s ok
    let f:=j.work.first
    let p:=slot f.header
    let u:=s.put p (s.mem 60)
    obtain ⟨mode,hl,cap,wLow,r63,cur,valid,ps,po,ph,pd,pw⟩:=ok
    have eqp : p=f.header+17 := rfl
    change p < R at cap
    change 128 ≤ f.header at hl
    change s.mem 63=f.header at r63
    change (p < j.q+10 ∨ j.q+19 ≤ p) at ps
    change (p < j.out ∨ j.out+19 ≤ p) at po
    change (p < f.job.top ∨ f.job.top+j.work.space ≤ p) at ph
    change (p < f.job.plan.dst ∨ f.job.last ≤ p) at pd
    change (p < wb ∨ wb+NativeFringeLayerWidthStep.high j ≤ p) at pw
    change NativeFringeLayerWidthStep.Valid j R wb u at valid
    have address : (pointer 63 17).eval s.mem=p := by
      change s.mem 63+17=p
      rw [r63,eqp]
    have saveOk : BEval R save s 1 u := by
      have act : BEval R (.store (pointer 63 17) (reg 60)) s 1 _ :=
        .store ⟨⟨Or.inl (by decide),by change s.mem 63 < R;omega⟩,by change 17 < R;omega⟩
          (.inr (by rw [address];omega)) ⟨.inl (by decide),cur⟩
      have value : (reg 60).eval s.mem=s.mem 60 := rfl
      simpa only [u,address,value,save] using act
    obtain ⟨k,words,z,L,t,l,r,post⟩:=native_advance_substring_layer_and_widths.1 R wb j u valid
    have output := post
    obtain ⟨kt,space,tr,outs,widths,ln,coord,endpoint,tokens,growth,ord,bound,zi,zo,frame⟩:=post
    rw [mode] at tr
    have jlo : 128 ≤ j.q := valid.1.1
    have jout : j.q+19 ≤ j.out := valid.1.2.1
    change ∀i,i∉NativeFringeLayerWidthStep.touched → (i<j.q+10 ∨ j.q+19 ≤ i) → (i<j.out ∨ j.out+19 ≤ i) →
      (i<f.job.top ∨ f.job.top+words ≤ i) → (i<f.job.plan.dst ∨ f.job.last ≤ i) → (i<f.header+3 ∨ f.header+11 ≤ i) →
      (i<wb ∨ wb+L.length ≤ i) → z.mem i=u.mem i at frame
    have pstay : z.mem p=u.mem p := frame p (quiet (by omega))
      ps po (ph.imp id (fun h=>by omega)) pd (.inr (by omega)) (pw.imp id (fun h=>by omega))
    have spent (i : ℕ) (tiny:i<64) (free:i∉NativeFringeLayerWidthStep.touched) : z.mem i=s.mem i := by
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,all⟩:=valid.1
      obtain ⟨data,_,_,_⟩ := firstAll _ all
      change NativeFringeLayerController.DataReady f R u at data
      obtain ⟨_,_,_,_,_,_,_,_,heap,_,_,_,_,_,dstFit,_⟩:=data
      change 128 ≤ f.job.top at heap
      change f.job.top+wordCharge f.job.N*f.job.n < f.job.plan.dst at dstFit
      have dst : 128 ≤ f.job.plan.dst := by omega
      have keep := frame i free (.inl (by omega)) (.inl (by omega)) (.inl (by omega)) (.inl (by omega)) (.inl (by omega)) (.inl (by omega))
      exact keep.trans (putEq _ _ _ _ (by omega))
    have keep63 : z.mem 63=f.header := (spent _ (by decide) (by decide)).trans r63
    let d:=z.put 60 (s.mem 60)
    have restoreOk : BEval R restore z 1 d := by
      have read : (cell 63 17).eval z.mem=s.mem 60 := by
        change z.mem (z.mem 63+17)=s.mem 60
        rw [keep63,←eqp,pstay];simp [u,NatState.put]
      change BEval _ (.set 60 (cell 63 17)) _ _ _
      rw [show d=z.put 60 ((cell 63 17).eval z.mem) by rw [read]]
      exact .set ⟨⟨⟨Or.inl (by decide),by omega⟩,by change 17 < R;omega⟩,Or.inr (by change 128 ≤ z.mem 63+17;omega),read.trans_lt cur⟩
    have ex : BEval R program s (1+(k+1)) d := .seq saveOk (.seq tr restoreOk)
    have mem60 : d.mem 60=s.mem 60 := by simp [d,NatState.put]
    have keep (i : ℕ) (nr:i≠60) : d.mem i=z.mem i := putEq _ _ _ _ nr
    refine ⟨1+(k+1),words,z,d,L,t,l,r,by omega,ex,?_,mem60,(keep 23 (by decide)).trans (spent _ (by decide) (by decide)),
      (keep 63 (by decide)).trans (spent _ (by decide) (by decide)),zi,zo,keep,?_⟩
    · rw [show 1+(k+1)-2=k by omega]
      exact output
    · intro i pfree free q o h dst header widths
      by_cases last:i=60
      · simpa only [last] using mem60
      exact (keep _ last).trans ((frame i free q o h dst header widths).trans (putEq _ _ _ _ pfree))
  · exact ⟨by dsimp [save,Cmd.room,pointer,Expr.need];decide,native_advance_substring_layer_and_widths.2 .runs,by dsimp [restore,Cmd.room,cell,pointer,Expr.need];decide⟩
