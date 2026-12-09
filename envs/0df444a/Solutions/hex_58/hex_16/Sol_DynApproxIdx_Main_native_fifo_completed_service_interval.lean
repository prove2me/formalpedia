-- Prove2me | solution 1 for DynApproxIdx.Main.native_fifo_completed_service_interval
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T19:51:31.443838+00:00
-- url     : https://prove2.me/submissions/449a28f9-54bd-4013-aa7b-fae7b357bcc8

import Theorems.hex_aa.hex_56.Thm_DynApproxIdx_Main_native_fifo_service_batch
import Theorems.hex_c1.hex_21.Thm_DynApproxIdx_Main_native_fifo_service_source_returns
import Theorems.hex_df.hex_83.Thm_DynApproxIdx_Main_native_fifo_service_dispatch
open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.NativeFIFO DynApproxIdx.Main.NativeFIFO.ServiceImage DynApproxIdx.Main.NativeFIFO.ServiceBatch
set_option maxHeartbeats 1500000
private theorem runAdd {w : ℕ} (L : BankProgram) (ω : ℕ → BitVec w) (c : BankConfig w) (a b : ℕ) :
    bankRun L ω c (a+b)=bankRun L ω (bankRun L ω c a) b := by
  change (bankStep L ω)^[a+b] c=_
  rw [Nat.add_comm,Function.iterate_add_apply]
  rfl


private theorem blockedStep {w : ℕ} (L : BankProgram) (ω : ℕ→BitVec w) (c : BankConfig w)
    (h:BankCompleted L c) :bankStep L ω c=c := by
  obtain ⟨⟨i,cmd⟩,inp⟩:=h;simp [bankStep,step,cmd,inp,List.getElem?_map,BankInstr.coreOpcode]
private theorem bankFixed {w : ℕ} (L : BankProgram) (ω : ℕ→BitVec w) (c : BankConfig w)
    (h:bankStep L ω c=c) (n : ℕ) : bankRun L ω c n=c := by
  induction n with
  | zero=> rfl
  | succ n ih=> rw [runAdd,ih];exact h
private theorem noEarly {w : ℕ} (L : BankProgram) (ω : ℕ→BitVec w) (c : BankConfig w) (n : ℕ)
    (done:¬BankCompleted L (bankRun L ω c n)) : ∀j≤ n,¬BankCompleted L (bankRun L ω c j) := by
  intro j hj block
  obtain ⟨v,hv⟩:=Nat.exists_eq_add_of_le hj
  apply done;rw [hv,runAdd,bankFixed L ω _ (blockedStep _ _ _ block)];exact block

private theorem hostUntil {w : ℕ} (L : BankProgram) (ω : ℕ→BitVec w) (ops : List (List ℕ)) (last i : ℕ)
    (c : BankConfig w) (n : ℕ) (early : ∀ a<n,¬BankCompleted L (bankRun L ω c a)) :
    (hostTick L ops last ω)^[n] (⟨i,c⟩:HostCursor w)=⟨i,bankRun L ω c n⟩ := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    rw [Function.iterate_succ_apply',ih (fun a ha=>early _ (by omega))]
    have openNow:=early n (by omega)
    simp only [hostTick,openNow,if_false]
    change (⟨i,bankStep L ω (bankRun L ω c n)⟩:HostCursor w)=⟨i,_⟩
    rw [show bankRun L ω c (n+1)=bankStep L ω (bankRun L ω c n) from Function.iterate_succ_apply' _ _ _]


private theorem hostMoves {w : ℕ} (L : BankProgram) (ops : List (List ℕ)) (last : ℕ) (ω : ℕ→BitVec w)
    (init : HostCursor w) (r i : ℕ) (c : BankConfig w) (start:(hostTick L ops last ω)^[r] init=⟨i,c⟩)
    (t : ℕ) (openNow:¬BankCompleted L (bankRun L ω c t)) :
    (hostTick L ops last ω)^[t+r] init=⟨i,bankRun L ω c t⟩:=by
  rw [Function.iterate_add_apply,start];exact hostUntil L ω ops last i c t (fun j hj=>noEarly L ω c t openNow j hj.le)

private theorem atSweep (L : BankProgram) (loc : Label→ℕ) (R : Program) (cap slice : ℕ)
    (link : ∀ l i,i<(block R cap slice loc l).length → L[loc l+i]?=(block R cap slice loc l)[i]?) :
    L[loc .sweep]?=some (copy (Reg.retireBase+2) Reg.sweepQuota) := link .sweep 0 (by change 0<6;decide)
theorem solution (core : StreamingJobStepSpec) (jobs : StreamingJobRunSpec) (linked : LinkedProgramSpec) (scan : OracleScanSpec)
    (R : Program) (cap slice k s : ℕ) (σ : List Op) (last op w : ℕ) (ω v : ℕ→BitVec w)
    (bg : Fin 3) (O : ℕ) (base : BankConfig w) (plan : List Op) (K V T : ℝ) :
    let L:=program R cap slice;let loc:=address R cap slice;let ask:=oracle R cap slice k σ last w;let init:=initialCursor w k
    let seen:=fun r=>(virtualLanes ask init v r).seen;let tick:=hostTick L (σ.map Op.words) last ω
    let reach:=fun c:BankConfig w=>∃r,tick^[r] init=⟨op,c⟩;let id:=(backgroundScript k σ op).tag;let η:=laneWords id v
    let lane:=ServiceBatch.Lane R η k s plan bg id O seen reach base
    6<2^(w-1) → DemandMatches (pairedLaneDemand ask init) ω v → SourceJobTimes R η k s plan (K*s) V → SourceJobCells R η k s plan T →
    ∀ (text : List ℕ) (q h : ℕ) (z : DeferredQueue) (arrivals prior : List Op) (c : BankConfig w),
      ServiceBatch.Ready k text bg c z.cursor h q (z.edits++arrivals) → c.cpu.pc=loc .serve →
      max 2 (max q (max z.cursor (max (snapshotJobs k text) (h+(z.edits++arrivals).length))))<2^(w-1) →
      lane prior c → c.cells.support.card≤O+⌊T⌋₊ → prior++z.issue k text q arrivals <+: plan →
      let issued:=z.issue k text q arrivals;let next:=z.next (snapshotJobs k text) q arrivals
      ∃ t≤(29+(⌊V⌋₊+1)*(R.length+25))*q+29, let d:=bankRun L ω c t
        d.cpu.pc=loc .sweep ∧ d.cpu.input=[] ∧ d.cpu.output=c.cpu.output ∧ lane (prior++issued) d ∧
        ServiceBatch.Ready k text bg d next.cursor (h+((z.edits++arrivals).length-next.edits.length)) (q-issued.length) next.edits ∧
        ∀j≤t,¬BankCompleted L (bankRun L ω c j) ∧ (bankRun L ω c j).cells.support.card≤O+⌊T⌋₊+3 := by
  intro L loc ask init seen tick reach id η lane fit matched times mems text q h z arrivals prior c wf pc wide inv space admitted issued nextQ
  have act:=native_fifo_service_source_returns core jobs linked scan R cap slice k s σ last op w ω v bg O base plan K V T fit matched times mems
  obtain ⟨t,time,p,empty,out,nextReady,⟨x,priorLane,cells,coin,input,output,regs⟩,peak⟩:=
    native_fifo_service_batch.2 (native_fifo_service_dispatch linked) R cap slice w ω k text bg plan lane ((⌊V⌋₊+1)*(R.length+25)) (O+⌊T⌋₊)
      act q h z arrivals prior c wf pc wide inv inv.input space admitted
  let d:=bankRun L ω c t
  have tBound:issued.length≤q := by simp [issued,DeferredQueue.issue,DeferredQueue.fromSnapshot,snapshotBatch];omega
  have op0:L[loc .sweep]?=some (copy (Reg.retireBase+2) Reg.sweepQuota) := atSweep L loc R cap slice (linked R cap slice).2
  have openD:¬BankCompleted L d:=by rintro ⟨⟨r,h⟩,_⟩;change d.cpu.pc=loc .sweep at p;rw [p,op0] at h;cases h
  have rd:reach d:=by obtain ⟨b,hb⟩:=inv.reached;exact ⟨t+b,hostMoves L _ last ω init b op c hb t openD⟩
  have fresh:lane (prior++issued) d := by
    refine ⟨rd,empty,(regs _ (by decide)).trans priorLane.one,(regs _ (by decide)).trans priorLane.zero,?_,?_,?_,?_,?_⟩
    · change otherBankCells d bg.val≤O;unfold otherBankCells;change d.cells=x.cells at cells;rw [cells];exact priorLane.others
    · intro b hb skip j;change d.cells=x.cells at cells;rw [cells];exact priorLane.banks b hb skip j
    · intro r low normal skip outside;exact (regs _ (by simp at skip;exact skip.1)).trans (priorLane.regs r low normal skip outside)
    · intro j ne;change d.cpu.coinPos=x.cpu.coinPos at coin;rw [coin];exact priorLane.coins j ne
    · obtain ⟨y,atY,closed,marks,bank,count⟩:=priorLane.source
      refine ⟨y,atY,closed,?_,?_,?_⟩
      · intro j hj;exact (regs _ (by unfold sourceMarks Reg.tmp;omega)).trans (marks j hj)
      · intro j;change d.cells=x.cells at cells;rw [cells];exact bank j
      · change d.cpu.coinPos=x.cpu.coinPos at coin;rw [coin];exact count
  exact ⟨t,time.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ tBound) _),p,empty,out,fresh,nextReady,
    fun j hj=>⟨noEarly L ω c t openD j hj,peak j hj⟩⟩
