-- Prove2me | solution 1 for DynApproxIdx.Main.native_rejected_edit_handler_floor
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-12T20:27:08.817292+00:00
-- url     : https://prove2.me/submissions/98ca23ab-dd40-4dec-a338-da44b9f718a5

import Definitions.hex_ca.hex_90.Def_DynApproxIdx_Main_NativeRejectedEditHandlerFloor
import Theorems.hex_06.hex_1b.Thm_DynApproxIdx_Main_native_install_fixed_scale_update_handlers
import Theorems.hex_16.hex_06.Thm_DynApproxIdx_Main_native_select_rejected_query_path
import Theorems.hex_09.hex_12.Thm_DynApproxIdx_Main_native_commit_rejected_edit_floor

open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.NativeRejectedEditHandlerFloor DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.NativeFallbackEditFrame (base rootCell)
open DynApproxIdx.Main.NativeRejectedHardQuery (flagCell commitCell gateTime)
open DynApproxIdx.Main.FixedScaleController (observe header directory)
open DynApproxIdx.Main.NativeLetterIngress (Edit)
set_option maxHeartbeats 1500000

private theorem consecutive {w} (P : Program) (η : ℕ→BitVec w) (s : Config w) (i j : ℕ) :
    run P η s (i+j)=run P η (run P η s i) j := by
  rw [Nat.add_comm i j,run,Function.iterate_add_apply]
  rfl

private theorem peakJoin {w : ℕ} {a b d : Config w} {X Y : ℕ}
    (first : usedCells b≤usedCells a+(X : ℕ)) (later : usedCells d≤usedCells b+(Y : ℕ)) :
    usedCells d≤usedCells a+(X+Y : ℕ) := by
  calc
    usedCells d ≤ usedCells b+(Y : ℕ) := later
    _ ≤ (usedCells a+(X : ℕ))+(Y : ℕ) := add_le_add_left first _
    _ = usedCells a+(X+Y : ℕ) := by rw [ENat.natCast_add,add_assoc]

theorem solution : NativeRejectedEditHandlerFloor.Spec := by
  intro σ w prob arena B top a b tmp wb mid row rb root i count t L e old T goodEdit goodQuery η u P next editPc ready
  let ret:=FixedScaleDispatch.commitPc next
  let atEdit:=FixedScaleDispatch.endPc next
  let atReject:=NativeInstallUpdateHandlers.rejectedEntry atEdit goodEdit
  obtain ⟨gateCode,editCode⟩:=native_install_fixed_scale_update_handlers prob arena goodEdit goodQuery
  obtain ⟨kind,pos,letter,data⟩:=ready.decoded
  have flagU : (observe u).mem flagCell=1 := ready.rejected
  obtain ⟨g,gb,gate,gateInput,gateOutput,gateHeap,gateEarly,gatePeak⟩:=native_select_rejected_query_path
    σ w flagCell atEdit atReject true P η u (observe u) (by decide) (by change 140<cap σ;have := ready.memory;omega)
    ready.width.2.1 ready.width.2.2 editPc gateCode ⟨fun _ _=>rfl,rfl,rfl⟩ flagU
  let v:=run P η u g
  have high (j : ℕ) (lo : 128 ≤ j) : v.mem j=u.mem j := gateHeap j (Or.inr lo) (by omega) (by omega)
  have readTag : (observe v).mem 4=e.tag := (congrArg BitVec.toNat (gateHeap 4 (Or.inl (by decide)) (by decide) (by decide))).trans kind
  have readPos : (observe v).mem 45=i := (congrArg BitVec.toNat (gateHeap 45 (Or.inl (by decide)) (by decide) (by decide))).trans pos
  have readLetter : e.rawInput (observe v) := by
    cases e with
    | deletion => trivial
    | insertion a => exact (congrArg BitVec.toNat (gateHeap 46 (Or.inl (by decide)) (by decide) (by decide))).trans letter
  have vData : (observe v).input=[] := gateInput.trans data
  have localReady := ready.body (observe v) vData readTag readPos readLetter (fun _ lo=>congrArg BitVec.toNat (high _ lo))
  have vCount : (observe v).mem commitCell=count :=
    (congrArg BitVec.toNat (high _ (by decide))).trans ready.counter.1
  obtain ⟨h,endAt,id,L',hb,allocation,leftSpace,mono,extension,size,finish,_,elapsed,empty,output,countNow,rejected,image,cfg,finalHeap,peakH⟩:=
    native_commit_rejected_edit_floor σ w B top a b tmp wb mid row rb root i count t L e old T (observe v)
      localReady vData vCount ready.counter.2 ready.width.1 P η atReject ret next v gate editCode ⟨fun _ _=>rfl,rfl,rfl⟩
  let total:=g+h
  let d:=run P η v h
  have executed : run P η u total=d := by unfold total d;rw [consecutive]
  have earliest (j : ℕ) (lt : j<total) : ¬IsCompleted P (run P η u j) := by
    by_cases inGate : j < g
    · exact gateEarly _ inGate
    · rw [show j=g+(j-g) by omega,consecutive]
      intro tooSoon
      have speed : time P η v≤(j-g : ℕ) := by
        unfold time
        exact iInf_le_of_le _ (iInf_le_of_le tooSoon le_rfl)
      rw [elapsed] at speed
      have le := ENat.natCast_le_natCast.mp speed
      dsimp [total] at lt
      omega
  have totalBound : total≤budget t old e i id := by
    change g≤gateTime at gb
    change h≤NativeCommitRejectedEdit.work t old e i id at hb
    change g+h≤gateTime+NativeCommitRejectedEdit.work t old e i id
    omega
  refine ⟨total,endAt,id,L',totalBound,allocation,leftSpace,mono,extension,size,executed ▸ finish,?_,earliest,executed ▸ empty,
    ?_,executed ▸ countNow,executed ▸ rejected,executed ▸ image,executed ▸ cfg,?_,?_⟩
  · rw [executed];exact ⟨⟨0,by rw [finish];exact editCode.next⟩,empty⟩
  · rw [executed,output,gateOutput]
  · rw [executed]
    exact fun j lo no away=>(finalHeap j lo no away).trans (high j lo)
  · have gateLe : NativeFallbackGate.allowance flagCell≤budget t old e i id := by
      unfold budget;exact Nat.le_add_right_of_le le_rfl
    have bothLe : NativeFallbackGate.allowance flagCell+NativeCommitRejectedEdit.work t old e i id≤budget t old e i id := le_rfl
    intro l le
    by_cases inGate : l≤g
    · obtain ⟨coin,peak⟩:=gatePeak l inGate
      exact ⟨coin,peak.trans (add_le_add_right (ENat.natCast_le_natCast.mpr gateLe) _)⟩
    · rw [show l=g+(l-g) by omega,consecutive]
      obtain ⟨coin,space⟩:=peakH (l-g) (by dsimp [total] at le;omega)
      obtain ⟨coinV,spaceV⟩:=gatePeak g le_rfl
      exact ⟨coin.trans coinV,(peakJoin spaceV space).trans (add_le_add_right (ENat.natCast_le_natCast.mpr bothLe) _)⟩
