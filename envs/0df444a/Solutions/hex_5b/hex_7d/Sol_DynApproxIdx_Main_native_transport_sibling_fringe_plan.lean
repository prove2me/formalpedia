-- Prove2me | solution 1 for DynApproxIdx.Main.native_transport_sibling_fringe_plan
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T17:55:33.058514+00:00
-- url     : https://prove2.me/submissions/a6a1351e-644c-4d7c-a36c-d7b86323c231

import Definitions.hex_e8.hex_ca.Def_DynApproxIdx_Main_NativeFringePhaseTransport
import Theorems.hex_f9.hex_80.Thm_DynApproxIdx_Main_native_transport_fringe_invocation
import Theorems.hex_17.hex_dc.Thm_DynApproxIdx_Main_native_compose_query_side_visits
open DynBrooks DynApproxIdx.Main RangeTree.RAM TemporarySideJournal NativeLazyParseSide NativeAllQuerySides
open NativeSubstringArmExecution NativeSubstringPassInput NativeReadyPartitionInvocation NativeJointFringePartition NativeFringePhaseTransport
open NativeFringeInvocationFrame
set_option maxHeartbeats 2600000

theorem solution : NativeFringePhaseTransport.Spec := by
  intro R w N top a b p perm temp ω s d clear space layout lo idsFit old
  dsimp only
  intro frame r62 r63
  obtain ⟨sb,dst,hh,ii⟩:=clear
  obtain ⟨heap,wp,leftP,rightP,sd,hd,td,hq,tq,qs,qf⟩:=layout
  have ready0:=old
  obtain ⟨good,_,_,_,_,_,_,_,tl,hl,_,il,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩:=ready0
  have big : 128 ≤ b.job.plan.sideBase := by omega
  have logs (i : ℕ) (h:i∈(visit p perm ω (ids a) temp s.coinPos).log) : p.querySide ≤ i := by
    obtain ⟨j,hj,rfl|rfl⟩:=(native_compose_query_side_visits w p perm temp ω s.coinPos (ids a)).2.2.2.2 i h <;> omega
  have high (i : ℕ) (loi:128 ≤ i) (rg:i < b.job.plan.sideBase ∨ a.job.plan.dst+3*a.job.n ≤ i) (below:i < p.querySide) :
      (hypothetical b (TemporarySideJournal.observe d)).mem i=(hypothetical b ((TemporarySideJournal.observe s).put 62 b.instruction)).mem i := by
    have same := frame i loi (by omega) (fun j hj=>by have :=idsFit j hj;omega) (.inl (by omega)) (fun h=>by have :=logs i h;omega)
    have ne : i≠62 := by omega
    simpa [hypothetical,TemporarySideJournal.observe,NatState.put,Function.update_of_ne ne] using
      (show (if b.job.plan.sideBase ≤ i ∧ i < b.job.plan.sideBase+b.job.plan.radix then NativeSubstringPassInput.flag b.job.side (i-b.job.plan.sideBase) else (d.mem i).toNat) =
        (if b.job.plan.sideBase ≤ i ∧ i < b.job.plan.sideBase+b.job.plan.radix then NativeSubstringPassInput.flag b.job.side (i-b.job.plan.sideBase) else (s.mem i).toNat) by rw [same])
  have readyR62 : (hypothetical b (TemporarySideJournal.observe d)).mem 62=
      (hypothetical b ((TemporarySideJournal.observe s).put 62 b.instruction)).mem 62 := by
    simp [hypothetical,TemporarySideJournal.observe,NatState.put,show ¬b.job.plan.sideBase ≤ 62 by omega,r62]
  have readyR63 : (hypothetical b (TemporarySideJournal.observe d)).mem 63=
      (hypothetical b ((TemporarySideJournal.observe s).put 62 b.instruction)).mem 63 := by
    simp [hypothetical,TemporarySideJournal.observe,NatState.put,show ¬b.job.plan.sideBase ≤ 63 by omega,r63]
  have gd:=good
  obtain ⟨wl,wh,bl,bh,leftLow,leftHigh,rightLow,rightHigh,gcap,valid⟩:=gd
  have same (i : ℕ) (src:footprint b i) :
      (hypothetical b (TemporarySideJournal.observe d)).mem i=(hypothetical b ((TemporarySideJournal.observe s).put 62 b.instruction)).mem i := by
    unfold footprint Within at src
    rcases src with h|h|h|h|h|h <;> exact high i (by omega) (by omega) (by omega)
  have bits (x : Packet) (h:x∈b.job.plan.items) :
      (hypothetical b (TemporarySideJournal.observe d)).mem (b.job.plan.sideBase+x.1)=NativeSubstringPassInput.flag b.job.side x.1 := by
    have fit: x.1 < b.job.plan.radix := (valid x h).1
    unfold hypothetical
    simp [show b.job.plan.sideBase+x.1 < b.job.plan.sideBase+b.job.plan.radix by omega]
  exact native_transport_fringe_invocation R b _ _ old readyR62 readyR63 same bits
