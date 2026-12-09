-- Prove2me | solution 1 for DynApproxIdx.Main.native_fifo_advances_snapshot_history
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T20:16:14.238105+00:00
-- url     : https://prove2.me/submissions/a6c53c34-aa85-4da7-9f36-ef9d169d941b

import Definitions.hex_88.hex_b1.Def_DynApproxIdx_Main_NativeSnapshotHistory
import Theorems.hex_c5.hex_6b.Thm_DynApproxIdx_Main_native_fifo_half_phase_progress
import Theorems.hex_d0.hex_76.Thm_DynApproxIdx_Main_native_fifo_preserves_open_log_while_suspended

open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.NativeFIFO DynApproxIdx.Main.NativeFIFO.SnapshotArenas

private theorem leftBound {w : ℕ} (h : History w) (s r : ℕ) : h.remaining s r ≤ h.total:=by
  unfold History.remaining PhaseSlicing.remaining
  split  <;>omega

theorem solution (linked : LinkedProgramSpec) (core : SourceCoroutineSpec) (cap : ℕ) (flush : Flushes cap) (R : Program) (slice k w : ℕ)
    (σ : List Op) (wide:12*widthReq k σ ≤ w) (h : History w) (ctl : ReplayController) (edits : List Op) (ω : ℕ→BitVec w) (c : BankConfig w)
    (launch:h.Launch k σ ctl.frozen ctl.baseSize) (prior:h.AtAge R ctl.baseSize ctl.age ctl.frozen edits c) :
    let L:=program R cap slice;let loc:=address R cap slice;let q:=History.quota ctl.baseSize;let svc:=ctl.quota cap
    c.cpu.pc=loc .workSlice → c.cpu.mem Reg.one=1 → c.cpu.mem Reg.zero=0 → c.cpu.mem Reg.service=BitVec.ofNat w svc →
    q+svc+2 < 2^(w-1) → ∃ t ≤ 300*(q+2),let d:=bankRun L ω c t
      d.cpu.pc=loc .initSlice ∧ h.AtAge R ctl.baseSize (ctl.age+1) ctl.frozen edits d ∧
      (∀ b≠snapshotBank,∀ a,d.cells (b,a)=c.cells (b,a)) ∧
      (∀ r,2 ≤ r → r≠Reg.tmp → r≠Reg.remaining → r≠Reg.workReady →
        (r < workerMarks R ∨ workerMarks R+seededSnapshot.length ≤ r) → d.cpu.mem r=c.cpu.mem r) ∧
      d.cpu.input=c.cpu.input ∧ d.cpu.output=c.cpu.output ∧ d.cpu.coinPos=c.cpu.coinPos ∧
      ∀ j ≤ t,¬BankCompleted L (bankRun L ω c j) ∧
        ((bankRun L ω c j).cells.support.card:ℕ∞) ≤ (otherBankCells c snapshotBank:ℕ∞)+
          (147+4*ctl.frozen.base.length+7*ctl.frozen.logRev.length+45*(2^Nat.clog 2 ctl.frozen.logRev.length)+7*edits.length+1:ℕ) :=by
  intro L loc q svc pc one zero service fit
  let n:=h.remaining ctl.baseSize ctl.age;let j:=h.spent ctl.baseSize ctl.age
  let flag:=h.ready ctl.baseSize ctl.age
  let ex:=if flag then 0 else if svc=0 then min n q else n
  let done:=flag || decide (n < q ∨ svc≠0)
  have schedule:=(native_fifo_half_phase_progress cap flush ctl launch.scaleMin).2.1 q h.total
  change ex+h.remaining ctl.baseSize (ctl.age+1)=n ∧ done=h.ready ctl.baseSize (ctl.age+1) ∧ _ ∧ _ ∧ _ at schedule
  have nj:n ≤ h.total:=leftBound h _ _
  have nj':h.remaining ctl.baseSize (ctl.age+1) ≤ h.total:=leftBound h _ _
  have total:j+n=h.total:=by dsimp only [j,History.spent];change h.total-n+n=h.total;omega
  have age:j+ex=h.spent ctl.baseSize (ctl.age+1):=by unfold History.spent;have :=schedule.1;omega
  have exn:ex ≤ n:=by have :=schedule.1;omega
  have exq:ex ≤ q:=schedule.2.2.2.2 launch.deadline
  have sem:=native_fifo_preserves_open_log_while_suspended linked core R cap slice k w σ wide h.swapped h.previousScale ctl.baseSize ctl.frozen.base
    ctl.frozen.logRev.reverse edits launch.scaleMin launch.previousFit launch.currentFit (by simpa using launch.arrivals) ω (fun _=>0) h.origin c
    j n q svc ctl.frozen.view.length flag launch.seed (total ▸ launch.deadline) (launch.input j (by omega))
    (fun i hi=>launch.running _ (by omega)) (total ▸ launch.completed) pc one zero prior.workReady prior.workQuota service fit prior.marks prior.bank prior.log
  obtain ⟨t,tlim,ep,ready,marks,words,active,others,regs,inp,out,pos,openNow,peak⟩:=sem
  let d:=bankRun L ω c t
  change t ≤ 300*(ex+2) at tlim
  have cap:128 ≤ workerMarks R:=by simp [workerMarks]
  have low (r : ℕ) (h2 : 2 ≤ r) (hi:r < 128) (rt:r≠Reg.tmp) (rr:r≠Reg.remaining) (rf:r≠Reg.workReady) :
      d.cpu.mem r=c.cpu.mem r:=regs r h2 rt rr rf (Or.inl (by omega))
  have ptr:Pointers (physical w h.swapped) d.cpu.mem:=by
    obtain ⟨a,b,c0,d0,e⟩:=prior.pointers
    exact ⟨(low _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans a,(low _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans b,
      (low _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans c0,(low _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans d0,(low _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans e⟩
  have image:h.AtAge R ctl.baseSize (ctl.age+1) ctl.frozen edits d:=by
    refine ⟨ptr,(low _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans prior.workQuota,?_,?_,?_,active⟩
    · change d.cpu.mem Reg.workReady=(if done then 1 else 0) at ready;rw [schedule.2.1] at ready;exact ready
    · change SourcePCMarks d _ _ (h.atStep (j+ex)).pc at marks;rwa [age] at marks
    · intro a ha;have eq:=words a;change d.cells (snapshotBank,a)=(if _ then _ else (h.atStep (j+ex)).mem a) at eq
      rw [if_neg ha,age] at eq;exact eq
  refine ⟨t,by omega,ep,image,others,regs,inp,out,pos,?_⟩
  intro t' ht;refine ⟨openNow t' ht,?_⟩
  obtain ⟨i,hi,usage⟩:=peak t' ht;change i ≤ ex at hi
  have bound:=launch.peak (j+i) (by omega)
  change _ ≤ (otherBankCells c snapshotBank:ℕ∞)+usedCells (h.atStep (j+i))+(7*edits.length+1:ℕ) at usage
  calc _ ≤ _:=usage
       _ ≤ _:=add_le_add (add_le_add (le_refl _) bound) (le_refl _)
       _ = _:=by push_cast;ac_rfl
