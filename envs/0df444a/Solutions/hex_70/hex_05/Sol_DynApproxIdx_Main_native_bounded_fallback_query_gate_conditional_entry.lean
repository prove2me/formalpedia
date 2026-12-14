-- Prove2me | solution 1 for DynApproxIdx.Main.native_bounded_fallback_query_gate_conditional_entry
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-14T00:18:03.528881+00:00
-- url     : https://prove2.me/submissions/40b1acc2-f13f-44c2-a40a-4812ab42b517

import Definitions.hex_ef.hex_80.Def_DynApproxIdx_Main_NativeBoundedFallbackQueryGateConditionalEntry
import Theorems.hex_16.hex_06.Thm_DynApproxIdx_Main_native_select_rejected_query_path
import Theorems.hex_0f.hex_73.Thm_DynApproxIdx_Main_native_bounded_fallback_input_gate_frame
import Theorems.hex_44.hex_43.Thm_DynApproxIdx_Main_native_bounded_fallback_cutoff_input

open DynApproxIdx.Main
open DynBrooks RangeTree.RAM
open NativeBoundedFallbackQueryRAMConditional (Input)
open NativeRejectedHardQuery (flagCell)

theorem solution :
    DynApproxIdx.Main.NativeBoundedFallbackQueryGateConditionalEntry.Spec := by
  intro σ bits frame B top root inv a b tmp k x names P T tail κ s R η hard rejected c input flag cpc code hmatches hwidth
  have addrFit : flagCell < cap σ := by
    change flagCell < (σ+3)^8
    calc
      flagCell < 3^8 := by norm_num [flagCell,NativeRejectedHardQuery.flagCell,FixedScaleController.header]
      _ ≤ (σ+3)^8 := Nat.pow_le_pow_left (by omega) 8
  have clogPos : 0 < Nat.clog 2 (σ+3) := Nat.clog_pos (by decide) (by omega)
  have bitsPos : 0 < bits := by
    have hbase : 0 < 8*((NativeFallbackGate.loadFlag flagCell).degree+1) := by omega
    exact lt_of_lt_of_le (Nat.mul_pos hbase clogPos) hwidth
  have hGateRun := native_select_rejected_query_path
    (σ := σ) (w := bits) (addr := flagCell) (entry := hard) (rejected := rejected)
    (flag := true) (R := R) (η := η) (c := c) (s := s)
    (by decide) addrFit bitsPos hwidth cpc code hmatches flag
  obtain ⟨ticks,tickBound,pc,inputEq,outputEq,heap,early,peak⟩ := hGateRun
  let d := DynBrooks.run R η c ticks
  let s' : NatState := ⟨fun j=>(d.mem j).toNat,d.input,d.output⟩
  have frameMem : ∀j,Outside 64 j → j≠7 → j≠8 → s'.mem j=s.mem j := by
    intro j out n7 n8
    change (d.mem j).toNat=s.mem j
    have h := heap j out n7 n8
    have hm := hmatches.mem j out
    exact (congrArg BitVec.toNat h).trans hm
  have stateInput : s'.input=s.input := by
    change d.input=s.input
    exact inputEq.trans hmatches.input
  have stateOutput : s'.output=s.output := by
    change d.output=s.output
    exact outputEq.trans hmatches.output
  have read' := native_bounded_fallback_input_gate_frame (cap σ) frame a b tmp root inv k T.length κ P tail s s' input.read frameMem stateInput
  have snapshot' : ∀u,NativeRawSearch.Args u k P.length T.length (reportingKind κ) → u.mem 16=a → u.mem 17=b →
      u.mem 37=tmp → u.mem 40=root → u.mem 48=inv →
      u.mem 31=(if ShortWindow.canEdit κ then 1 else 0) → NativeNumericFormation.wordsAt u.mem a P →
      (∀j,128≤j → (j<a ∨ a+P.length≤j) → u.mem j=s'.mem j) →
      P.length≤NativeBoundedFallbackQueryInput.cutoff κ T.length k →
      NativeSnapshotFallback.Input (cap σ) B top root inv a b tmp k x names P T κ u := by
    intro u args d16 d17 d37 d40 d48 d31 words highFrame short
    apply input.snapshot u args d16 d17 d37 d40 d48 d31 words
    · intro j hj hout
      calc
        u.mem j=s'.mem j := highFrame j hj hout
        _=s.mem j := frameMem j (.inr hj) (by omega) (by omega)
    · simpa [NativeBoundedFallbackQueryRAMConditional.cutoff] using short
  have input' : Input (cap σ) frame B top root inv a b tmp k x names P T tail κ s' := ⟨read',snapshot'⟩
  have cutoff' := native_bounded_fallback_cutoff_input (cap σ) frame a b tmp root inv k T.length κ P tail s' read'
  have match' : Matches s' (view d) := ⟨fun _ _=>rfl,rfl,rfl⟩
  exact ⟨ticks,d,s',tickBound,rfl,by simpa using pc,input',cutoff',match',stateInput,stateOutput,frameMem⟩
