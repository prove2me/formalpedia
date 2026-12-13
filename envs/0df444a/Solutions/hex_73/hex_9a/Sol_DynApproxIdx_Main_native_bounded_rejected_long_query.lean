-- Prove2me | solution 1 for DynApproxIdx.Main.native_bounded_rejected_long_query
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T18:46:59.4573+00:00
-- url     : https://prove2.me/submissions/b85084c8-4aec-4dae-985d-3362c0e35873

import Definitions.hex_92.hex_9b.Def_DynApproxIdx_Main_NativeBoundedRejectedLongQuery
import Theorems.hex_0a.hex_f9.Thm_DynApproxIdx_Main_native_bounded_fallback_long_physical_bare
import Theorems.hex_d5.hex_1e.Thm_DynApproxIdx_Main_native_commit_fixed_scale_operation

open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.NativeBoundedRejectedLongQuery DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.NativeRejectedHardQuery (commitCell commitTime)
open DynApproxIdx.Main.NativeBoundedFallbackQueryInput (Input cutoff)
open DynApproxIdx.Main.NativeBoundedFallbackQueryRAM (fallbackTime)
open DynApproxIdx.Main.NativeBoundedFixedScaleResidualHandler (Code)
open DynApproxIdx.Main.FixedScaleDispatch (increment)
open DynApproxIdx.Main.FixedScaleController (header)
set_option maxHeartbeats 2600000

private theorem consecutive {w} (P : Program) (η : ℕ→BitVec w) (s : Config w) (i j : ℕ) :
    run P η s (i+j)=run P η (run P η s i) j := by
  rw [Nat.add_comm i j,run,Function.iterate_add_apply]
  rfl

private def observe {w : ℕ} (u : Config w) : NatState := ⟨fun j=>(u.mem j).toNat,u.input,u.output⟩
private theorem observed {w : ℕ} (u : Config w) : Matches (observe u) (view u) := ⟨fun _ _=>rfl,rfl,rfl⟩

private theorem peakJoin {w : ℕ} {a b d : Config w} {X Y : ℕ}
    (first : usedCells b≤usedCells a+(X : ℕ)) (later : usedCells d≤usedCells b+(Y : ℕ)) :
    usedCells d≤usedCells a+(X+Y : ℕ) := by
  calc
    usedCells d ≤ usedCells b+(Y : ℕ) := later
    _ ≤ (usedCells a+(X : ℕ))+(Y : ℕ) := add_le_add_left first _
    _ = usedCells a+(X+Y : ℕ) := by rw [ENat.coe_add,add_assoc]

private theorem firstComplete {w : ℕ} (P : Program) (η : ℕ→BitVec w) (s : Config w) (t : ℕ)
    (done : IsCompleted P (run P η s t)) (earlier : ∀j<t,¬IsCompleted P (run P η s j)) :
    complete P η s=some (run P η s t) ∧ time P η s=(t : ℕ∞) := by
  classical
  have reached : ∃n,IsCompleted P (run P η s n) := ⟨t,done⟩
  have min := Nat.find_min' reached done
  have eq : Nat.find reached=t := by
    refine le_antisymm min (Nat.le_of_not_gt (fun h=>earlier _ h (Nat.find_spec reached)))
  refine ⟨?_,?_⟩
  · simp [complete,reached,eq]
  · unfold time
    refine le_antisymm (iInf_le_of_le t (iInf_le_of_le done le_rfl)) (le_iInf (fun j=>le_iInf (fun h=>?_)))
    exact ENat.natCast_le_natCast.mpr (Nat.le_of_not_gt (fun h0=>earlier _ h0 h))

theorem solution : NativeBoundedRejectedLongQuery.Spec := by
  intro σ w frame B top root inv a b tmp k count P T tail κ s input tailNil long countAt cellFit countFit wide
    R η rejected commit next c atStart code start
  subst tail
  obtain ⟨positive,queryWide,commitWide⟩:=wide
  obtain ⟨qTicks,qBound,answer,pcEnd,inputEnd,outputEnd,keep,queryEarly,queryUsage⟩ :=
    native_bounded_fallback_long_physical_bare σ w frame a b tmp root inv k T.length P T [] κ s input rfl long
      queryWide R η rejected c atStart code.query start
  let qCost:=((program frame).emit.size+2)*(4*P.length+18+fallbackTime none P.length T.length k κ)
  have qBound' : qTicks≤qCost := by
    simpa [qCost,NativeBoundedFallbackLongPhysicalBare.command,program] using qBound
  have endInput : (run R η c qTicks).input=[] := inputEnd
  have endOutput : (run R η c qTicks).output=c.output := outputEnd
  let c₁:=run R η c qTicks
  let c₂:={c₁ with pc:=commit}
  have c₁pc : c₁.pc=rejected+(program frame).emit.size := pcEnd
  have cellFloor : 128≤NativeCommitFixedScaleOperation.cell := by
    change 128≤FixedScaleController.header+2
    unfold FixedScaleController.header
    norm_num
  have jumpEval : run R η c₁ 1=c₂ := by
    change step R η c₁=c₂
    simp only [step,c₁pc,code.return_,c₂]
  have stateCount : (observe c₂).mem commitCell=count := by
    have hkeep := keep commitCell cellFloor
    have hstart := start.mem commitCell (Or.inr cellFloor)
    have hmem : (c₁.mem commitCell).toNat=count := hkeep.trans (hstart.trans countAt)
    simpa [observe,c₂] using hmem
  have stateInput : (observe c₂).input=[] := by simpa [observe,c₂,c₁] using endInput
  obtain ⟨z,zBound,endZ,doneZ,completeZ,timeZ,countZ,inputZ,outputZ,heapZ,earlyZ,usageZ⟩ :=
    native_commit_fixed_scale_operation σ w count commit next R η c₂ (observe c₂)
      cellFloor cellFit countFit commitWide rfl
      code.commit code.next (observed c₂) stateInput stateCount
  have commitBound : z ≤ commitTime := by simpa [commitTime] using zBound
  let total:=qTicks+1+z
  have jumpFromStart : run R η c (qTicks+1)=c₂ := by
    rw [consecutive]
    exact jumpEval
  have finalRun : run R η c total=run R η c₂ z := by
    unfold total
    rw [show qTicks+1+z=(qTicks+1)+z by omega,consecutive,jumpFromStart]
  have finish : IsCompleted R (run R η c total) := by rw [finalRun];exact doneZ
  have early (i : ℕ) (before : i<total) : ¬IsCompleted R (run R η c i) := by
    by_cases hq : i<qTicks
    · exact queryEarly i hq
    · by_cases hj : i=qTicks
      · subst i
        intro completed
        rcases completed with ⟨⟨pc,hpc⟩,_⟩
        have retAt : R[(run R η c qTicks).pc]?=some (.jmp commit) := by
          rw [pcEnd]
          exact code.return_
        rw [retAt] at hpc
        exact Instr.noConfusion (Option.some.inj hpc)
      · by_cases hret : i=qTicks+1
        · subst i
          rw [jumpFromStart]
          exact earlyZ 0 (by omega)
        · have hi : i=qTicks+1+(i-(qTicks+1)) := by omega
          rw [hi,consecutive,jumpFromStart]
          exact earlyZ _ (by dsimp [total] at before;omega)
  obtain ⟨complete_,actual⟩:=firstComplete R η c total finish early
  refine ⟨total,[],?_,answer,?_⟩
  · unfold total work
    change qTicks+1+z ≤ qCost+1+commitTime
    omega
  · dsimp
    refine ⟨finalRun ▸ endZ,complete_,actual,finalRun ▸ inputZ,?_,finalRun ▸ countZ,?_,?_⟩
    · rw [finalRun,outputZ]
      simpa [c₂,c₁] using outputEnd
    · intro j prop no
      obtain ⟨lo,apartA,apartB,apartTmp⟩:=prop
      rw [finalRun]
      have hmem := heapZ j (Or.inr lo) no
      apply BitVec.eq_of_toNat_eq
      have hq : (c₁.mem j).toNat=(c.mem j).toNat := keep j lo
      have hjmp : c₂.mem j=c₁.mem j := by simp [c₂]
      exact (congrArg BitVec.toNat hmem).trans ((congrArg BitVec.toNat hjmp).trans hq)
    · intro i hi
      by_cases hq : i≤qTicks
      · obtain ⟨coin,peak⟩:=queryUsage i hq
        have room : i ≤ space frame P T k κ := by
          unfold space
          have := qBound'
          omega
        have castRoom : (i:ℕ∞)≤(space frame P T k κ : ℕ∞) := by exact_mod_cast room
        exact ⟨coin,peak.trans (by simpa [add_comm] using add_le_add_left castRoom (usedCells c))⟩
      · by_cases hafter : i=qTicks+1
        · subst i
          rw [jumpFromStart]
          obtain ⟨coin,peak⟩:=queryUsage qTicks le_rfl
          have jumpPeak : usedCells c₂≤usedCells c₁+1 := by
            calc
              usedCells c₂=usedCells c₁ := by simp [c₂,usedCells]
              _≤usedCells c₁+1 := le_add_of_nonneg_right (by simp)
          have room : qTicks+1 ≤ space frame P T k κ := by
            unfold space
            have := qBound'
            omega
          have castRoom : (qTicks+1:ℕ∞)≤(space frame P T k κ:ℕ∞) := by exact_mod_cast room
          exact ⟨coin,peakJoin peak jumpPeak |>.trans
            (by simpa [add_comm] using add_le_add_left castRoom (usedCells c))⟩
        · have idx : i=qTicks+1+(i-(qTicks+1)) := by omega
          rw [idx,consecutive,jumpFromStart]
          obtain ⟨coinZ,peakZ⟩:=usageZ (i-(qTicks+1)) (by dsimp [total] at hi;omega)
          obtain ⟨coinQ,peakQ⟩:=queryUsage qTicks le_rfl
          have jumpPeak : usedCells c₂≤usedCells c₁+1 := by
            calc
              usedCells c₂=usedCells c₁ := by simp [c₂,usedCells]
              _≤usedCells c₁+1 := le_add_of_nonneg_right (by simp)
          have qPeak : usedCells c₁≤usedCells c+(qTicks : ℕ) := (queryUsage qTicks le_rfl).2
          have room : qTicks+1+commitTime ≤ space frame P T k κ := by
            unfold space
            have := qBound'
            have := commitBound
            omega
          have roomN : qTicks+1+NativeCommitFixedScaleOperation.allowance ≤ space frame P T k κ := by
            simpa [commitTime,NativeRejectedHardQuery.commitTime] using room
          have castRoom : (qTicks+1+NativeCommitFixedScaleOperation.allowance:ℕ∞)≤
              (space frame P T k κ:ℕ∞) := by exact_mod_cast roomN
          have c2coin : c₂.coinPos=c₁.coinPos := by simp [c₂]
          exact ⟨coinZ.trans (c2coin.trans coinQ), (peakJoin (peakJoin qPeak jumpPeak) peakZ).trans
            (by simpa [add_comm] using add_le_add_left castRoom (usedCells c))⟩
