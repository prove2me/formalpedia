-- Prove2me | solution 1 for DynApproxIdx.Main.native_complete_rejected_fixed_scale_query
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T23:00:33.766392+00:00
-- url     : https://prove2.me/submissions/4a45b16e-e7ad-49d9-b90b-cc2efb1d6815

import Definitions.hex_8b.hex_54.Def_DynApproxIdx_Main_NativeRejectedFixedScaleOperation
import Theorems.hex_65.hex_e6.Thm_DynApproxIdx_Main_native_fixed_scale_operation_dispatch
import Theorems.hex_37.hex_c8.Thm_DynApproxIdx_Main_native_install_fixed_scale_residual_handlers
import Theorems.hex_cf.hex_c0.Thm_DynApproxIdx_Main_native_run_rejected_hard_query

open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.NativeRejectedFixedScaleOperation DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.FixedScaleController (observe header)
open DynApproxIdx.Main.FixedScaleDispatch (Result Header overhead)
open DynApproxIdx.Main.NativeRejectedHardQuery (Protected commitCell)
set_option maxHeartbeats 1500000

private theorem consecutive {w} (P : Program) (η : ℕ→BitVec w) (s : Config w) (i j : ℕ) :
    run P η s (i+j)=run P η (run P η s i) j := by
  rw [Nat.add_comm i j,run,Function.iterate_add_apply]
  rfl

private theorem firstComplete {w} (P : Program) (η : ℕ→BitVec w) (s : Config w) (t : ℕ)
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


private theorem peakJoin {w : ℕ} {a b d : Config w} {X Y : ℕ}
    (first : usedCells b≤usedCells a+(X : ℕ)) (later : usedCells d≤usedCells b+(Y : ℕ)) :
    usedCells d≤usedCells a+(X+Y : ℕ) := by
  calc
    usedCells d ≤ usedCells b+(Y : ℕ) := later
    _ ≤ (usedCells a+(X : ℕ))+(Y : ℕ) := add_le_add_left first _
    _ = usedCells a+(X+Y : ℕ) := by rw [ENat.coe_add,add_assoc]


theorem solution : NativeRejectedFixedScaleOperation.Spec := by
  intro σ w probPower arenaPower frame B top root inv a b tmp k count tree names P T κ updates fast η c R e entry ready
  let update:=FixedScaleDispatch.endPc e
  let hard:=update+(updates update).length
  let ret:=FixedScaleDispatch.commitPc e
  let residual:=fun hard=>NativeFixedScaleResidualHandler.handler frame hard ret fast
  have built := native_install_fixed_scale_residual_handlers probPower arenaPower frame updates fast
  obtain ⟨f,fb,decoded,earlyF,peakF⟩:=(native_fixed_scale_operation_dispatch probPower arenaPower updates residual).2.2.1
    σ w k count T [] (.qry κ P) ready.domain η c entry (by simpa using ready.supplied) ready.current
  let u:=run R η c f
  change Result e update hard (.qry κ P) k count T [] c u at decoded
  obtain ⟨tag,text,credit,decoded⟩:=decoded
  simp only [ready.residual,List.append_nil] at decoded
  obtain ⟨atHard,size,remaining,output,heap⟩:=decoded
  have readied := ready.fallback (observe u) remaining size tag text credit
    (fun j lo=>congrArg BitVec.toNat (heap j lo))
  obtain ⟨g,out,gb,correct,next,_,elapsed,inp,answer,counter,preserve,peak⟩:=native_run_rejected_hard_query
    σ w frame B top root inv a b tmp k count tree names P T κ (observe u) readied ready.width R η hard
    (NativeFixedScaleResidualHandler.rejected hard fast) ret e u atHard built ⟨fun _ _=>rfl,rfl,rfl⟩
  let v:=run R η u g
  let t:=f+g
  have executed : run R η c t=v := consecutive R η c f g
  have stopped : IsCompleted R (run R η c t) := by
    rw [executed]
    exact ⟨⟨0,by rw [next];exact built.next⟩,inp⟩
  have before (i : ℕ) (lt : i < t) : ¬IsCompleted R (run R η c i) := by
    by_cases earlier : i < f
    · exact earlyF _ earlier
    · rw [show i=f+(i-f) by omega,consecutive]
      intro h
      have fastFinish : time R η u≤(i-f : ℕ) := by
        unfold time
        exact iInf_le_of_le (i-f) (iInf_le_of_le h le_rfl)
      rw [elapsed] at fastFinish
      have impossible : g ≤ i-f := ENat.natCast_le_natCast.mp fastFinish
      dsimp [t] at lt
      omega
  obtain ⟨complete_,actual⟩:=firstComplete R η c t stopped before
  have frontCost : f≤overhead+4*P.length := by simpa [FixedScaleDispatch.charge,ready.residual] using fb
  have finalKeep (j : ℕ) (off : Protected a b tmp P.length T.length j) (no : j≠commitCell) : v.mem j=c.mem j :=
    (preserve j off no).trans (heap j off.1)
  refine ⟨t,out,by dsimp [t];omega,correct,executed ▸ next,complete_,actual,executed ▸ inp,?_,?_,?_,?_⟩
  · rw [executed,answer,output]
  · have kAt := congrArg BitVec.toNat (finalKeep header ready.keepHeader.1 (by decide))
    have nAt := congrArg BitVec.toNat (finalKeep (header+3) ready.keepHeader.2 (by decide))
    rw [executed]
    exact ⟨kAt.trans ready.current.1,nAt.trans ready.current.2.1,counter⟩
  · intro j off no
    rw [executed]
    exact finalKeep j off no
  · intro i bound
    by_cases early : i≤f
    · obtain ⟨coin,space⟩:=peakF i early
      exact ⟨coin,space.trans (add_le_add_right (ENat.natCast_le_natCast.mpr (by omega)) _)⟩
    · rw [show i=f+(i-f) by omega,consecutive]
      obtain ⟨coin,space⟩:=peak (i-f) (by dsimp [t] at bound;omega)
      obtain ⟨coinA,spaceA⟩:=peakF f le_rfl
      exact ⟨coin.trans coinA,peakJoin spaceA space⟩
