-- Prove2me | solution 1 for DynApproxIdx.Main.native_preserve_edit_dictionary_through_row_commit
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T12:44:08.517615+00:00
-- url     : https://prove2.me/submissions/c676cd8f-2975-4ea5-86d1-81f74828a2a5

import Definitions.hex_9a.hex_f4.Def_DynApproxIdx_Main_NativeCommitEditDictionary
import Theorems.hex_bb.hex_70.Thm_DynApproxIdx_Main_native_transport_signature_reachable_records

open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.RangeTree.RAM DynApproxIdx.Main.FixedScaleController
open DynApproxIdx.Main.NativeCommitEditDictionary DynApproxIdx.Main.SignatureProvenance DynApproxIdx.Main.SignatureArena
open DynApproxIdx.Main.NativeCompiledParseEdit (changed)
open DynApproxIdx.Main.NativeMeasuredSplice (touched)
open DynApproxIdx.Main.MeasuredSpliceCompanion (base)
open DynApproxIdx.Main.DirectoryParseRepair (passCell cutCell removeCell arrayCell lengthCell)
set_option maxHeartbeats 2000000

theorem solution : NativeCommitEditDictionary.Spec := by
  intro σ w p W cache ω c u v so sn wo wn words root lower L' L'' beforeCommit commitOut start done
    a b top state table trace fit limitEq comp jobs dFloor rowBefore lowerFloor lowerTop oldDst newDst packets work journal log
    emitted published incoming inputPlaced inputFloor framed output startFrame
  change top ≤ a.U at fit
  have tFloor : 160 ≤ top := by change 160 ≤ a.top+wo+wn; omega
  have safeChange (i : ℕ) (lo : 128 ≤ i) (hi : i < top) : ¬changed a.arena top (top+words) i := by
    have noEdit : i∉NativeReplacementTree.regs := by
      simp [NativeReplacementTree.regs, SignatureArena.spliceRegisters, SignatureArena.splitRegisters, SignatureArena.joinWorkRegs]
      omega
    have noMeasure : i∉NativeMeasuredSplice.registers := by
      simp [NativeMeasuredSplice.registers, SignatureArena.spliceRegisters, SignatureArena.splitRegisters, SignatureArena.joinWorkRegs]
      omega
    unfold changed touched base
    simp [noEdit,noMeasure]
    omega
  have commitFrame (i : ℕ) (lo : 128 ≤ i) (hi : i < top) (region : lower ≤ i ∨ i=header+9) :
      start.mem i=beforeCommit.mem i := by
    have rowHigh : 160 ≤ rowAddress a.table a.pass := by unfold rowAddress; omega
    have inside : 160 ≤ i ∨ i=137 := by
      change lower ≤ i ∨ i=137 at region
      omega
    have passDef : passCell=142 := rfl
    have cutDef : cutCell=145 := rfl
    have removeDef : removeCell=146 := rfl
    have arrayDef : arrayCell=147 := rfl
    have lengthDef : lengthCell=148 := rfl
    refine (startFrame i (by omega) (by omega) (by omega) (by omega)).trans ?_
    exact output.2.2.2.2.2.2.2 i lo (by omega) (by change i≠136;omega)
      (by
        rcases region with h | h
        · omega
        · change i=137 at h
          omega)
      (by
        rcases region with h | h
        · omega
        · change i=137 at h
          omega) (safeChange i lo hi)
  obtain ⟨bank,mid,sampleFrame,relayFrame⟩:=framed
  let banked := (SignatureArena.observe u).put 50 p.root
  have bankFootprint : NativeSignatureReachabilityTransport.Frames incoming.mem banked.mem
      (optional incoming 50 p.dictionary) := by
    intro node hn offset ho
    have bound := inputFloor node hn
    have idx : 160 ≤ node+offset := by omega
    change ((SignatureArena.observe u).put 50 p.root).mem (node+offset)=
      ((SignatureArena.observe c).put 50 p.root).mem (node+offset)
    have eq := bank.2.2.2 (node+offset) (.inr (by omega))
      (by change node+offset≠156;omega) (by change node+offset≠157;omega)
    simpa [NatState.put, show node+offset≠50 by omega, SignatureArena.observe] using congrArg BitVec.toNat eq
  have bankPointer : banked.mem 50=incoming.mem 50 := rfl
  obtain ⟨_,bankNodes⟩:=native_transport_signature_reachable_records.2.2 p.radix (cap σ) a.top p.radix a.top
    50 50 incoming banked p.dictionary inputPlaced le_rfl le_rfl bankPointer bankFootprint
  have floor (node : ℕ) (occurs : node∈optional state 50 table) : lower ≤ node := by
    by_cases earlier : node < a.top
    · have reused : node∈optional banked 50 p.dictionary := published.2.2 node occurs earlier
      exact inputFloor node (bankNodes ▸ reused)
    · omega
  have preCommit (i : ℕ) (lo : 128 ≤ i) (hi : i < top) : beforeCommit.mem i=(SignatureArena.observe v).mem i := by
    have rel : beforeCommit.mem i=mid.mem i := by
      have regs : ∀j∈NativeRelayLoadedPatch.changed,j<64 := by decide
      apply relayFrame i (fun h => by have := regs i h;omega) (.inl (by change i < b.oldDst;omega)) (.inl (by change i < b.newDst;omega))
      all_goals
        intro id h
        change i≠68*a.U+id
        omega
    have samp : mid.mem i=(TemporarySideJournal.observe v).mem i := by
      apply sampleFrame i lo
      refine ⟨.inl (by omega), ?_, .inl (by omega), ?_⟩
      · intro id h
        omega
      · intro h
        have z := log i h
        omega
    exact rel.trans samp
  have rootWord : start.mem (header+9)=root := by
    have word := emitted.2.2.2.2.2.2.2.2.1
    exact (commitFrame _ (by decide) (by change 137 < top;omega) (.inr rfl)).trans
      ((preCommit _ (by decide) (by change 137 < top;omega)).trans word)
  have retained (i : ℕ) (lo : lower ≤ i) (hi : i < top) : start.mem i=state.mem i := by
    have rowHigh : 160 ≤ rowAddress a.table a.pass := by unfold rowAddress;omega
    have above : 160 ≤ i := by omega
    change start.mem i=((SignatureArena.observe v).put 50 root).mem i
    rw [show ((SignatureArena.observe v).put 50 root).mem i=(SignatureArena.observe v).mem i by
      simp [NatState.put, show i≠50 by omega]]
    exact (commitFrame i (by omega) hi (.inl lo)).trans (preCommit i (by omega) hi)
  have original : optionPlaced p.radix (cap σ) top state 50 table := published.1
  have footprint : NativeSignatureReachabilityTransport.Frames state.mem start.mem (optional state 50 table) := by
    intro node occurs offset hoff
    have bound : node+13 ≤ top := by
      cases eq : table with
      | none => rw [eq] at occurs; exact (Finset.notMem_empty _ occurs).elim
      | some tree =>
        rw [eq] at original occurs
        exact (native_transport_signature_reachable_records.2.1 p.radix (cap σ) top (state.mem 50) state.mem
          (encode tree) original node occurs).2
    exact retained _ (by have := floor node occurs;omega) (by omega)
  have pointer : start.mem (header+9)=state.mem 50 := rootWord.trans (by rfl)
  obtain ⟨resident,nodes⟩:=native_transport_signature_reachable_records.2.2 p.radix (cap σ) top p.radix (top+words)
    50 (header+9) state start table original le_rfl (by omega) pointer footprint
  exact ⟨resident,rootWord,nodes,fun i hi=>floor i (nodes ▸ hi)⟩
