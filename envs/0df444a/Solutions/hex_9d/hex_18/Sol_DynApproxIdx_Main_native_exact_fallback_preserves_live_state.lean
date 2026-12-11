-- Prove2me | solution 1 for DynApproxIdx.Main.native_exact_fallback_preserves_live_state
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T22:51:15.489656+00:00
-- url     : https://prove2.me/submissions/c495b8b3-8576-4eb9-8892-b1b04366f708

import Definitions.hex_47.hex_fa.Def_DynApproxIdx_Main_NativeSnapshotFallbackFrame
import Theorems.hex_38.hex_72.Thm_DynApproxIdx_Main_native_materialize_raw_text_snapshot
import Theorems.hex_b4.hex_3c.Thm_DynApproxIdx_Main_native_raw_query_fixed_workspace
import Theorems.hex_22.hex_ef.Thm_DynApproxIdx_Main_native_command_link

open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.NativeSnapshotFallback DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.NativeRawSearch (Args)
open DynApproxIdx.Main.NativeRawApproximateStart (Ready)
open DynApproxIdx.Main.NativeNumericFormation (wordsAt)
set_option maxHeartbeats 1500000

private theorem lengthCode (b : Block) (pc : ℕ) : (b.code pc).length=b.size := by
  induction b generalizing pc <;> simp [Block.code,Block.size, *] <;> omega

private theorem splitCode {R pc a b} (code : At R pc ((Block.seq a b).code pc)) :
    At R pc (a.code pc) ∧ At R (pc+a.size) (b.code (pc+a.size)) := by
  have full : At R pc (a.code pc ++ b.code (pc+a.size)) := code
  refine ⟨?_,?_⟩
  · intro j jl
    rw [full j (by simp [lengthCode] at jl ⊢;omega),List.getElem?_append_left jl]
  · intro j jr
    have length := lengthCode a pc
    have h := full (a.size+j) (by simp [lengthCode] at jr ⊢;omega)
    rw [List.getElem?_append_right (by omega),length,Nat.add_sub_cancel_left,←Nat.add_assoc] at h
    exact h

private theorem consecutive {w} (P : Program) (η : ℕ→BitVec w) (s : Config w) (i j : ℕ) :
    run P η s (i+j)=run P η (run P η s i) j := by
  rw [Nat.add_comm i j,run,Function.iterate_add_apply]
  rfl

private theorem setup {R B top root inv a b tmp k x names P T κ s d}
    (arg : Input R B top root inv a b tmp k x names P T κ s)
    (source : NativeRawSnapshot.Source R B top root inv b x names T d) (got : wordsAt d.mem b T)
    (keep : ∀j,j ∉ NativeRawSnapshot.scratch → (j < b ∨ b+T.length ≤ j) → d.mem j=s.mem j) :
    Ready R tmp a b P T (ShortWindow.canEdit κ) d ∧ Args d k P.length T.length (reportingKind κ) := by
  have below := source.imageLow
  have reg (j : ℕ) (lo : j < 64) (ex : j ∉ NativeRawSnapshot.scratch) : d.mem j=s.mem j :=
    keep j ex (Or.inl (by omega))
  refine ⟨⟨⟨(reg 16 (by decide) (by decide)).trans arg.patternBase,source.image,
    (reg 31 (by decide) (by decide)).trans arg.mode,arg.firstLow,source.imageLow,arg.firstHigh.trans ?_,arg.imageHigh,
    arg.patternLetters,source.letters,?_,got⟩,(reg 37 (by decide) (by decide)).trans arg.temp⟩,?_⟩
  · have := arg.imageHigh
    omega
  · intro j hj
    have lo:=arg.firstLow
    have hi:=arg.firstHigh
    have ex : a+j ∉ NativeRawSnapshot.scratch := by simp [NativeRawSnapshot.scratch];omega
    exact (keep (a+j) ex (Or.inl (by omega))).trans (arg.patternWords j hj)
  · exact ⟨(reg 0 (by decide) (by decide)).trans arg.args.credit,(reg 1 (by decide) (by decide)).trans arg.args.pattern,
      source.len,(reg 4 (by decide) (by decide)).trans arg.args.reportAll⟩

private theorem widen {σ bits : ℕ} (a : Cmd) (b : Cmd) (degree : a.degree ≤ b.degree)
    (wide : (8*(b.degree+1))*Nat.clog 2 (σ+3) ≤ bits) : (8*(a.degree+1))*Nat.clog 2 (σ+3) ≤ bits := by
  have le:8*(a.degree+1)≤8*(b.degree+1) := by omega
  exact (Nat.mul_le_mul_right _ le).trans wide

theorem solution : NativeSnapshotFallbackFrame.Spec := by
  intro σ bits B top root inv a b tmp k x names P T κ s arg wide R η pc c atPC code start
  let snapshot:=NativeRawSnapshot.program
  let search:=NativeRawSearch.program
  obtain ⟨codeA,codeB⟩:=splitCode (a:=snapshot.emit) (b:=search.emit) code
  have wideA := widen (σ:=σ) snapshot NativeSnapshotFallback.program (by exact le_max_left ..) wide
  have wideB := widen (σ:=σ) search NativeSnapshotFallback.program (by exact le_max_right ..) wide
  have snap := native_materialize_raw_text_snapshot
  obtain ⟨i,u,ib,unroll,letters,up,uo,preserve,source⟩:=snap.1 _ _ _ _ _ _ x names T s arg.source
  obtain ⟨j,jb,endA,midMatch,earlyA,spaceA⟩:=native_command_link snapshot snap.2 σ bits wideA s u i unroll R η pc c atPC codeA start
  let mid:=run R η c j
  have timeA : j ≤ snapshotTime x T.length := jb.trans (Nat.mul_le_mul_left _ ib)
  have inp : mid.input=c.input := midMatch.input.trans (up.trans start.input.symm)
  have out : mid.output=c.output := midMatch.output.trans (uo.trans start.output.symm)
  obtain ⟨ready,args⟩:=setup arg source letters preserve
  have low : 128 ≤ tmp := by have := source.imageLow;have := arg.imageHigh;omega
  obtain ⟨q,ans,qb,correct,endB,ip,ot,earlyB,spaceB⟩:=native_raw_query_fixed_workspace
    σ bits tmp a b k P T κ u low arg.workspace arg.creditFit arg.scriptFit ready args wideB R η _ mid endA codeB midMatch
  refine ⟨j+q,ans,by omega,correct,?_,?_,?_,?_,?_,?_⟩
  · rw [consecutive,endB]
    change pc+snapshot.emit.size+search.emit.size=pc+(snapshot.emit.size+search.emit.size)
    omega
  · rw [consecutive,ip,inp]
  · rw [consecutive,ot,out]
  · intro j low off no
    rw [consecutive]
    have right := (spaceB q le_rfl).2.1 j low no
    apply right.trans
    apply BitVec.eq_of_toNat_eq
    exact (midMatch.mem j (Or.inr low)).trans
      ((preserve j (by simp [NativeRawSnapshot.scratch];omega) off).trans (start.mem j (Or.inr low)).symm)
  · intro r hr
    by_cases earlier : r < j
    · exact (earlyA r earlier).2.2
    · rw [show r=j+(r-j) by omega,consecutive]
      exact earlyB (r-j) (by omega)
  · intro r hr
    have boundAll : (j : ℕ∞) ≤ (snapshotTime x T.length : ℕ) := ENat.natCast_le_natCast.mpr timeA
    by_cases earlier : r ≤ j
    · have h:=spaceA r earlier
      refine ⟨h.1,h.2.trans ?_⟩
      exact add_le_add_right (ENat.natCast_le_natCast.mpr (by omega : r ≤ snapshotTime x T.length+136)) _
    · have join : run R η c r=run R η mid (r-j) := by
        rw [←consecutive,show j+(r-j)=r by omega]
      rw [join]
      obtain ⟨tape,_,peak⟩:=spaceB (r-j) (by omega)
      have midPeak := (spaceA j le_rfl).2
      refine ⟨tape.trans (spaceA j le_rfl).1,peak.trans ?_⟩
      calc
        usedCells mid + 136 ≤ (usedCells c+(j : ℕ∞))+136 := add_le_add_left midPeak _
        _ ≤ usedCells c+(snapshotTime x T.length +136 : ℕ) := by
          push_cast
          rw [←add_assoc]
          exact add_le_add_left (add_le_add_right boundAll _) _
