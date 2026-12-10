-- Prove2me | solution 1 for DynApproxIdx.Main.native_commit_parse_row_and_advance_patch
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T18:29:13.187281+00:00
-- url     : https://prove2.me/submissions/793c9ddd-f15f-4ee2-b7bf-e930b4214708

import Definitions.hex_86.hex_a1.Def_DynApproxIdx_Main_NativeCommitAndAdvanceEditPatch
import Theorems.hex_f3.hex_79.Thm_DynApproxIdx_Main_native_fixed_scale_parse_row_commit
import Theorems.hex_32.hex_f9.Thm_DynApproxIdx_Main_native_advance_edit_patch_header
open DynBrooks DynApproxIdx.Main RangeTree.RAM FixedScaleController DirectoryParseRepair NativePatchWindowLoad NativeNumericFormation
open NativeMeasuredSplice NativeReplacementTree OrderedNameTable MeasuredSequence NativeCommitAndAdvanceEditPatch
set_option maxHeartbeats 4200000
set_option maxRecDepth 15000

private theorem retained {a : Arena} {top words i : ℕ} (above:150 ≤ i) (below:i<160) (start:160 ≤ top) (C:160 ≤ a.C) (jobs:160 ≤ a.jobs) :
    ¬NativeCompiledParseEdit.changed a top (top+words) i := by
  have lowRegs : ∀j∈NativeMeasuredSplice.registers,j<64 := by decide
  have lowReplace : ∀j∈NativeReplacementTree.regs,j<64 := by decide
  have cb : a.C ≤ MeasuredSpliceCompanion.base a.C top := by unfold MeasuredSpliceCompanion.base;omega
  rintro (touch|rep|other)
  · rcases touch with h|h|h|h
    · have h':=lowRegs i h;omega
    · omega
    · omega
    · omega
  · have h:=lowReplace i rep;omega
  · simp only [Finset.mem_insert,Finset.mem_singleton] at other;omega

theorem solution : NativeCommitAndAdvanceEditPatch.Spec := by
  intro mode a j H D top U q row x i n width side rs old s rank removed start added x' L input count cap rf of_ sf af r1 r2 r3 r4
  have ready := native_fixed_scale_parse_row_commit mode a j H D top U q row x i n width side rs old
  refine ⟨⟨ready.1,native_advance_edit_patch_header.2.2.1⟩,?_⟩
  obtain ⟨k,words,u,done,tr,kt,wt,out⟩:=ready.2.1 s input count
  have topLo : 160 ≤ top := by have a:=input.floor;have b:=input.directory;unfold minSource at a;omega
  have capTop : top ≤ a.limit := by have h:=input.capacity;omega
  have aC : 160 ≤ a.C := by have h:=input.arena.2.2.1;omega
  have aJ : 160 ≤ a.jobs := by
    have bound:=input.arena.2.2.2.1
    unfold MeasuredSpliceCompanion.base at bound
    omega
  have saved (i : ℕ) (above:150 ≤ i) (below:i<160) : u.mem i=s.mem i := by
    have r : 160 ≤ rowAddress D j := by have a:=input.directory;unfold rowAddress;omega
    have f := out.2.2.2.2.2.2.2
    exact f i (by omega) (by change i≠142;omega) (by change i≠136;omega) (by omega) (by omega) (retained above below topLo aC aJ)
  obtain ⟨d,advance,newCut,newRemove,newArray,newLength,di,doo,frame⟩:=native_advance_edit_patch_header.1 a.R rank removed start added u cap rf of_ sf af
    ((saved _ (by decide) (by decide)).trans r1) ((saved _ (by decide) (by decide)).trans r2)
    ((saved _ (by decide) (by decide)).trans r3) ((saved _ (by decide) (by decide)).trans r4)
  have after := out.2.2.2.2.1
  have columns (i : ℕ) (low:160 ≤ i) : d.mem i=u.mem i := frame i (by change i≠145;omega) (by change i≠146;omega)
    (by change i≠147;omega) (by change i≠148;omega)
  change k ≤ 190000*L^4 at kt
  refine ⟨k+4,words,u,d,done,.seq tr advance,by omega,wt,out,?_,?_,?_,?_,newCut,newRemove,newArray,newLength,?_,?_,?_,frame⟩
  · exact (frame _ (by decide) (by decide) (by decide) (by decide)).trans after.1
  · exact (frame _ (by decide) (by decide) (by decide) (by decide)).trans after.2.2.2.1
  · exact (frame _ (by decide) (by decide) (by decide) (by decide)).trans after.2.2.1
  · exact (frame _ (by decide) (by decide) (by decide) (by decide)).trans after.2.1
  · intro l r hi prior c
    have lo : 160 ≤ rowAddress D l := by have h:=input.directory;unfold rowAddress;omega
    exact (columns _ (by omega)).trans (prior c)
  · exact di.trans out.2.2.1
  · exact doo.trans out.2.2.2.1
