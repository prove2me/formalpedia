-- Prove2me | solution 1 for DynApproxIdx.Main.native_run_sampled_substring_fringe_frame
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T17:53:27.625165+00:00
-- url     : https://prove2.me/submissions/1a1b7589-fac6-4e55-a658-2483b5763e8d
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_ab.hex_26.Def_DynApproxIdx_Main_NativeRunSampledArmFrame
import Theorems.hex_9d.hex_22.Thm_DynApproxIdx_Main_native_realize_partition_from_tape
import Theorems.hex_00.hex_d0.Thm_DynApproxIdx_Main_native_prepare_partition_from_serialized_arm_frame
import Theorems.hex_f6.hex_c4.Thm_DynApproxIdx_Main_native_resume_sampled_fringe_frame
open DynBrooks DynApproxIdx.Main RangeTree.RAM TemporarySideJournal NativeLazyParseSide NativeAllQuerySides
open NativeSubstringArmExecution NativeSubstringCompression NativeNumericFormation NativeNumericBatch
open NativeReadyPartitionInvocation NativeRealizeArmPartition NativeSampledFringeArm NativeRunSampledFringe
set_option maxHeartbeats 2600000
set_option maxRecDepth 11000

private theorem leftAt {P A B : Program} {e : ℕ} (h : At P e (A++B)) : At P e A := by
  intro j hj;exact (h j (by simp;omega)).trans (List.getElem?_append_left hj)

private theorem smallLog {w : ℕ} (p : Planes) (perm temp : Cache) (ω : ℕ→BitVec w) (xs : List ℕ) (coin : ℕ) :
    (visit p perm ω xs temp coin).log.length ≤ 2*xs.length := by
  induction xs generalizing temp coin with
  | nil=>simp [visit]
  | cons x xs ih=>
    have h : (extra p x (perm x).isSome (temp x).isSome).length ≤ 2 := by cases perm x <;> cases temp x <;> simp [extra]
    rw [visit]
    dsimp only
    rw [List.length_append,List.length_cons]
    have tail := ih (if (perm x).isSome then temp else Function.update temp x
      (some (chosen ((perm x).or (temp x)) (ω coin)))) (coin+draws ((perm x).or (temp x)))
    omega

theorem solution : NativeRunSampledFringe.FrameSpec := by
  intro σ w N base top pc a p perm temp P ω c arg here entry
  let b:=chosenArm a p perm temp ω c.coinPos
  let v:=visit p perm ω (a.job.plan.items.map Prod.fst) temp c.coinPos
  have ⟨ready,gap,choices⟩:=native_realize_partition_from_tape (cap σ) w N top a p perm temp ω c arg.separate arg.ready
  have cooked : b.ready (cap σ) (hypothetical b (TemporarySideJournal.observe c)) := ready
  obtain ⟨n,nt,point,post,coins,persistent,temporary,endLog,journal,di,doo,preFrame,preRegs,alive,peak⟩:=
    native_prepare_partition_from_serialized_arm_frame σ w N base top pc b p perm temp P ω c arg.positive arg.sideWidth arg.baseFits
      arg.cacheLayout gap cooked arg.ids choices arg.topFloor arg.topCap arg.planeCap arg.packetCap arg.signFits
      arg.r40 arg.r41 arg.r42 arg.r43 arg.r60 (leftAt here) entry arg.persistent arg.temporary
  have lBound : v.log.length ≤ 2*a.job.n := by
    simpa only [v,List.length_map,NativeSubstringCompression.Job.n] using
      smallLog p perm temp ω (a.job.plan.items.map Prod.fst) c.coinPos
  have tail : top+v.log.length < cap σ := by have :=arg.topCap;omega
  obtain ⟨k,words,L,viewState,kt,wt,final,match_,out,coin,cp,ct,ptr,log,ii,oo,fromPrep,r23,r63,alive',peak'⟩:=
    native_resume_sampled_fringe_frame σ w N base top pc n b p perm v.cache v.log P ω c arg.computeWidth arg.cacheLayout arg.recordBelowCache
      arg.topFloor tail here point alive peak post endLog journal persistent temporary di doo
  refine ⟨k,words,L,viewState,kt.trans (Nat.add_le_add_right nt _),wt,final,match_,out,coin.trans coins,cp,ct,ptr,log,ii,oo,
    r23.trans (preRegs 23 (by decide) (by decide)),r63.trans (preRegs 63 (by decide) (by decide)),?_,alive',peak'⟩
  intro i low heap box header avoid lg no
  have limits:=arg.ready
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,res,_⟩:=limits
  have oldBox : i < a.job.plan.dst ∨ a.job.plan.dst+3*a.job.plan.items.length ≤ i := by
    change a.job.plan.dst+9*a.job.plan.items.length ≤ a.job.last at res
    omega
  exact (fromPrep i low heap box header).trans (preFrame i low oldBox avoid lg no)
