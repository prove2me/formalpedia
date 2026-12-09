-- Prove2me | solution 1 for DynApproxIdx.Main.native_fifo_charged_service_from_boundary
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T20:30:20.806329+00:00
-- url     : https://prove2.me/submissions/979627cc-726c-4bcd-873e-4b56f33f84ef

import Definitions.hex_a5.hex_ed.Def_DynApproxIdx_Main_NativeOperationServiceBoundary
import Theorems.hex_58.hex_16.Thm_DynApproxIdx_Main_native_fifo_completed_service_interval
import Theorems.hex_62.hex_fb.Thm_DynApproxIdx_Main_native_fifo_linear_snapshot_footprint
import Theorems.hex_c6.hex_6e.Thm_DynApproxIdx_Main_native_fifo_seven_bank_accounting
import Theorems.hex_0e.hex_fc.Thm_DynApproxIdx_Main_online_fifo_controller
open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.NativeFIFO DynApproxIdx.Main.NativeFIFO.SnapshotArenas
set_option maxHeartbeats 1500000
private theorem key {w b i : ℕ} (u : BankConfig w) : i∈bankKeys u b ↔ u.cells (b,i)≠0:=by
  unfold bankKeys;simp [Finset.mem_image,Prod.exists,Finsupp.mem_support_iff]
private theorem occupancy {w : ℕ} (u : BankConfig w) (b : ℕ) (x : Config w) (data : ∀ i,u.cells (b,i)=x.mem i) :
    usedCells x=((bankKeys u b).card:ℕ∞):=by
  let keys:=bankKeys u b
  have same:{i:ℕ | x.mem i≠0}=(keys:Set ℕ):=by
    ext i;change (x.mem i≠0) ↔ i∈bankKeys u b;rw [key,data]
  unfold usedCells;rw [same,Set.encard_coe_eq_coe_finsetCard]
private theorem appendState {w : ℕ} (R : Program) (η : ℕ→BitVec w) (start : Option (Config w)) (xs ys : List (List ℕ)) :
    stateFrom R η start (xs++ys)=stateFrom R η (stateFrom R η start xs) ys :=by
  induction xs generalizing start with
  | nil=>cases start <;>rfl
  | cons x xs ih=>cases start with
    | none=>cases ys <;>rfl
    | some c=>exact ih (complete R η (feed c x))
private theorem completingRun {w : ℕ} (R : Program) (η : ℕ→BitVec w) (s y : Config w) (done:complete R η s=some y) :
    ∃ n : ℕ,(n:ℕ∞) ≤ time R η s ∧ y=run R η s n:=by
  classical
  by_cases hit:∃ j,IsCompleted R (run R η s j)
  · refine ⟨Nat.find hit,?_,?_⟩
    · unfold time;refine le_iInf fun n=>le_iInf fun h=>?_ ;exact_mod_cast Nat.find_min' hit h
    · unfold complete at done;rw [dif_pos hit] at done;exact (Option.some.inj done).symm
  · simp [complete,hit] at done
private theorem reachedJob {w : ℕ} (R : Program) (η : ℕ→BitVec w) (inp : List ℕ) (ops : List (List ℕ))
    (i : ℕ) (feasible:i ≤ ops.length) (y : Config w) (rep:stateAt R η inp ops i=some y) :
    ∃ st,opStart R η inp ops i=some st ∧ ∃ n : ℕ,(n:ℕ∞) ≤ time R η st ∧ y=run R η st n:=by
  cases i with
  | zero=>
    have eq:stateAt R η inp ops 0=complete R η (initConfig w inp):=by
      unfold stateAt;rw [List.take_zero];cases complete R η (initConfig w inp) <;>rfl
    rw [eq] at rep;exact ⟨_,rfl,completingRun _ _ _ _ rep⟩
  | succ i=>
    have bound:i<ops.length:=by omega
    let o:=ops[i]
    have fetch:ops[i]?=some o:=List.getElem?_eq_getElem bound
    have after:stateAt R η inp ops (i+1)=(stateAt R η inp ops i).bind (fun x=>complete R η (feed x o)):=by
      unfold stateAt;rw [List.take_succ_eq_append_getElem bound,appendState]
      have val:= (List.getElem?_eq_some_iff.mp fetch).2;rw [val]
      cases stateFrom R η (complete R η (initConfig w inp)) (ops.take i) with
      | none=>rfl
      | some x=>simp only [Option.bind_some,stateFrom];cases complete R η (feed x o) <;>rfl
    rw [after] at rep
    cases prior:stateAt R η inp ops i with
    | none=>simp [prior] at rep
    | some x=>rw [prior,Option.bind_some] at rep;exact ⟨_,by simp [opStart,prior,fetch],completingRun _ _ _ _ rep⟩


private theorem splitBank {w} (c:BankConfig w) (b:ℕ) :
    (bankKeys c b).card+otherBankCells c b=c.cells.support.card:=by
  unfold bankKeys otherBankCells
  rw [Finset.card_image_of_injOn];exact Finset.card_filter_add_card_filter_not _
  intro x hx y hy same
  exact Prod.ext ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm) same

private theorem floorOcc {w : ℕ} (u:BankConfig w) (b:Fin 3) (x:Config w) (S:ℝ)
    (data:∀j,u.cells (b.val,j)=x.mem j) (cost:LeReal (usedCells x) S) : (bankKeys u b.val).card≤⌊S⌋₊:=by
  obtain ⟨z,mem,le⟩:=cost
  rw [occupancy u b.val x data] at mem
  have eq:(bankKeys u b.val).card=z:=by exact_mod_cast mem
  exact eq ▸ Nat.le_floor le
private theorem budgetPrefix {w} (R:Program) (η:ℕ→BitVec w) (k s:ℕ) (ops pre:List Op) (sub:pre<+:ops) (x:Config w)
    (atX:stateAt R η [k,s] (pre.map Op.words) pre.length=some x) (S:ℝ) (cost:SourceJobCells R η k s ops S) :
    LeReal (usedCells x) S:=by
  obtain ⟨rest,eq⟩:=sub
  have endX:stateAt R η [k,s] (ops.map Op.words) pre.length=some x:=by rw [←eq];simpa [stateAt,List.take_of_length_le (show (pre.map Op.words).length≤pre.length by simp)] using atX
  have fits:pre.length≤ops.length:=by rw [←eq];simp
  obtain ⟨st,hst,n,hn,same⟩:=reachedJob R η [k,s] (ops.map Op.words) pre.length (by simpa using fits) x endX
  exact same ▸ cost pre.length fits _ hst n hn
private theorem queueGrowth (k cap:ℕ) (σ:List Op) (i:ℕ) :
    let p:=(onlineReplay k cap σ i).1
    p.queue.edits.length≤p.age ∧ p.logRev.length≤p.age :=by
  let good:=fun (v:ReplayController×ReplayGhost)=>v.1.queue.edits.length≤v.1.age ∧ v.1.logRev.length≤v.1.age
  have step (v:ReplayController×ReplayGhost) (hv:good v) (o:Op):good (replayTransition k cap v o):=by
    obtain ⟨q,h⟩:=hv
    have ln:(releasedEdit (some o)).length≤1:=by cases o <;> simp [releasedEdit]
    change (v.1.advance k cap o).queue.edits.length≤(v.1.advance k cap o).age ∧ (v.1.advance k cap o).logRev.length≤(v.1.advance k cap o).age
    unfold ReplayController.advance;split
    · simp
    · simp only [DeferredQueue.next,List.length_drop,List.length_append];omega
  have all (xs:List Op) (v:ReplayController×ReplayGhost) (hv:good v):good (xs.foldl (replayTransition k cap) v):=by
    induction xs generalizing v with
    | nil=>exact hv
    | cons o os ih=>exact ih _ (step v hv o)
  exact all (σ.take i) (replayInitial k) ⟨le_rfl,le_rfl⟩
private theorem max_test (xs : List ℕ) (a b : ℕ) :
    xs.foldl max a ≤ b ↔ a ≤ b ∧ ∀ x ∈ xs, x ≤ b := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih => simp [ih, and_assoc]

private theorem size_bound (k : ℕ) (σ : List Op) (i : ℕ) (hi : i ≤ σ.length) :
    prefixSize k σ i ≤ maxLen k σ := by
  have h := (max_test _ _ _).mp (show maxLen k σ ≤ maxLen k σ from le_rfl)
  exact max_le (h.2 _ (List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), rfl⟩)) h.1



private theorem cursorBound (k cap:ℕ) (σ:List Op) (u r:ℕ) : (deferredQueue k σ u cap r).cursor≤ snapshotJobs k (textAt σ u):=by
  induction r with
  | zero=>exact Nat.zero_le _
  | succ r ih=>simp only [deferredQueue,DeferredQueue.next,DeferredQueue.fromSnapshot];omega
private theorem issueEq (k cap:ℕ) (s:ReplayController) (o:Op) :
    s.queue.issue k s.frozen.view (s.quota cap) (releasedEdit (some o))=s.issue k cap o:=by
  unfold ReplayController.issue;split
  · rename_i h;rw [h];simp [DeferredQueue.issue,DeferredQueue.fromSnapshot,snapshotBatch]
  · rfl

theorem solution (core:StreamingJobStepSpec) (jobs:StreamingJobRunSpec) (linked:LinkedProgramSpec) (scan:OracleScanSpec)
    (R:Program) (cap slice k:ℕ) (flush:Flushes cap) (hk:1≤k) (σ:List Op) (valid:ValidSeq σ) (last i:ℕ)
    (o:Op) (got:σ[i]?=some o) {w:ℕ} (width:cap+2*maxLen k σ+20<2^(w-1)) (ω v:ℕ→BitVec w)
    (st c:BankConfig w) (before:ℕ) (K V S T:ℝ) :
    let op:=i+1;let L:=program R cap slice;let loc:=address R cap slice;let A:=liveScript k σ op;let B:=backgroundScript k σ op
    let ask:=oracle R cap slice k σ last w;let init:=initialCursor w k;let seen:=fun r=>(virtualLanes ask init v r).seen
    let reach:=fun d:BankConfig w=>∃r,(hostTick L (σ.map Op.words) last ω)^[r] init=⟨op,d⟩
    let p:=onlineReplay k cap σ i;let ctl:=p.1;let bg:=ctl.roles.background;let size:=prefixSize k σ B.start;let liveSize:=prefixSize k σ A.start
    let η:=laneWords B.tag v;let O:=otherBankCells c bg.val;let lane:=ServiceBatch.Lane R η k size B.history bg B.tag O seen reach c
    let svc:=ctl.quota cap;let ar:=releasedEdit (some o);let prior:=p.2.background;let z:=ctl.queue
    let issued:=ctl.issue k cap o;let next:=z.next (snapshotJobs k ctl.frozen.view) svc ar
    let m:=retiredCells L ω k σ B.start;let old:=m-sweptSlots m (phaseLength ctl.baseSize) ctl.age
    DemandMatches (demand R cap slice k σ last w) ω v → bankStart L ω [k] (σ.map Op.words) op=some st →
    bankRun L ω st before=c → reach c → ServiceBoundary R cap slice k σ last i ω v o c →
    c.cpu.pc=loc .serve → c.cpu.mem Reg.initReady=1 →
    SourceJobTimes R η k size B.history (K*size) V → SourceJobCells R η k size B.history T →
    SourceJobCells R (laneWords A.tag v) k liveSize A.history S →
    ∃ head ticks,head+(z.edits++ar).length=(ctl.logRev.reverse++ar).length ∧
      ticks≤(29+(⌊V⌋₊+1)*(R.length+25))*cap+29 ∧ let d:=bankRun L ω c ticks
      d.cpu.pc=loc .sweep ∧ d.cpu.input=[] ∧ d.cpu.output=c.cpu.output ∧ lane (prior++issued) d ∧
      ServiceBatch.Ready k ctl.frozen.view bg d next.cursor (head+((z.edits++ar).length-next.edits.length)) (svc-issued.length) next.edits ∧
      (∀j≤ticks,¬BankCompleted L (bankRun L ω c j) ∧ (bankRun L ω c j).cells.support.card≤O+⌊T⌋₊+3) ∧
      O+⌊T⌋₊+3≤600*(1+nAt k σ op)+⌊S⌋₊+⌊T⌋₊+old := by
  intro op L loc A B ask init seen reach p ctl bg size liveSize η O lane svc ar prior z issued next m old matchNow start path reached service pc ready times mems liveCells
  obtain ⟨_,empty,fixed,clock,_,_,_,_,⟨h,_,launch,current⟩,initializer,⟨x,atX,_,liveBank⟩,⟨head,headLen,wf⟩,_,oldCount,_⟩:=service
  have ctlInfo:=online_fifo_controller k cap σ (flush k hk σ valid) i (List.getElem?_eq_some_iff.mp got).choose.le
  obtain ⟨ac,bc,ra⟩:=ctlInfo.1.distinct
  have idB:B.start=(phaseStarts k σ i).2:=rfl
  have scale:ctl.baseSize=size:=ctlInfo.1.baseSize
  have snap:ctl.frozen.view=textAt σ B.start:=ctlInfo.1.frozen
  have zc:ctl.queue=deferredQueue k σ B.start cap (i-B.start):=ctlInfo.1.queue
  have bLen:B.start≤σ.length:=ctlInfo.1.started.trans (List.getElem?_eq_some_iff.mp got).choose.le
  have sizeMax:size≤ maxLen k σ:=size_bound k σ B.start bLen
  have limit:snapshotJobs k ctl.frozen.view≤2*size:=by rw [snap];change prefixSize k σ B.start+(prefixSize k σ B.start-(textAt σ B.start).length)≤2*prefixSize k σ B.start;omega
  have cursor:z.cursor≤ snapshotJobs k ctl.frozen.view:=by dsimp only [z];rw [zc,snap];exact cursorBound .. 
  have qSmall:svc≤cap:=by dsimp [svc,ReplayController.quota];split <;>omega
  have count:=queueGrowth k cap σ i
  change ctl.queue.edits.length≤ctl.age ∧ ctl.logRev.length≤ctl.age at count
  have arrives:ar.length≤1:=by cases o <;>simp [ar,releasedEdit]
  have logs:(ctl.logRev.reverse++ar).length≤ctl.age+1:=by simp;omega
  have ageB:ctl.age<phaseLength ctl.baseSize:=by rw [ctlInfo.1.age,ctlInfo.1.baseSize];exact ctlInfo.1.beforeEnd
  have fit:max 2 (max svc (max z.cursor (max (snapshotJobs k ctl.frozen.view) (head+(z.edits++ar).length))))<2^(w-1):=by
    change head+(z.edits++ar).length=(ctl.logRev.reverse++ar).length at headLen
    simp only [phaseLength] at ageB;omega
  have act:=ctlInfo.2 o got
  have liveData:p.2.live++[o]=A.history:=act.1
  obtain ⟨rest,prefixB⟩:=act.2
  have prefixQ:prior++z.issue k ctl.frozen.view svc ar<+:B.history:=by rw [show z.issue k ctl.frozen.view svc ar=issued from issueEq ..];exact ⟨rest,prefixB⟩
  have priorPrefix:prior<+:B.history:=(List.prefix_append _ _).trans prefixQ
  have budgetA:(bankKeys c ctl.roles.live.val).card≤⌊S⌋₊:=
    floorOcc _ _ x _ liveBank.2.1 (budgetPrefix R _ k liveSize A.history (p.2.live++[o]) ⟨[],by simpa using liveData⟩ x atX S liveCells)
  have readPair:∃y,stateAt R η [k,size] (prior.map Op.words) prior.length=some y ∧ IsCompleted R y ∧ LaneBank R bg seen B.tag c y:=by
    rcases initializer with ⟨flag,_⟩|⟨_,N,_,_,_,y,src,cl,data⟩
    · rw [ready] at flag;have wpos:0<w:=by cases w <;>simp_all
      have non:(1:BitVec w)≠0:=by intro he;have H:=congrArg BitVec.toNat he;simp [wpos.ne'] at H
      exact False.elim (non flag)
    · exact ⟨y,scale ▸ src,cl,data⟩
  obtain ⟨y,srcB,closedB,marksB,bankB,coinsB⟩:=readPair
  have budgetB:(bankKeys c bg.val).card≤⌊T⌋₊:=floorOcc _ _ y _ bankB (budgetPrefix R η k size B.history prior priorPrefix y srcB T mems)
  have whole: c.cells.support.card≤O+⌊T⌋₊:=by have sum:=splitBank c bg.val;dsimp only [O];omega
  have ln:lane prior c:=by
    refine ⟨reached,empty,wf.one,wf.zero,le_rfl,fun _ _ _ _=>rfl,fun _ _ _ _ _=>rfl,fun _ _=>rfl,y,?_,closedB,marksB,bankB,coinsB⟩
    obtain ⟨rest,eq⟩:=priorPrefix;rw [←eq];simpa [stateAt,List.take_of_length_le (show (prior.map Op.words).length≤prior.length by simp)] using srcB
  have native:=native_fifo_completed_service_interval core jobs linked scan R cap slice k size σ last op w ω v bg O c B.history K V T
    (by omega) matchNow times mems ctl.frozen.view svc head z ar prior c wf pc fit ln whole prefixQ
  obtain ⟨ticks,time,ep,inp,out,invar,wfEnd,peak⟩:=native
  have qi:z.issue k ctl.frozen.view svc ar=issued:=issueEq ..
  rw [qi] at invar wfEnd
  have worker:=(native_fifo_linear_snapshot_footprint cap k flush hk σ valid i (List.getElem?_eq_some_iff.mp got).choose R h c (ctl.logRev.reverse++ar) launch (ctl.age+1) current logs).1
  have split:=(native_fifo_seven_bank_accounting R cap slice w ω [k] (σ.map Op.words) op st start before).2.2
  rw [path] at split
  have bankBound:=split ctl.roles ac (Ne.symm ra) bc head _ wf.queue
  simp only [List.length_map,List.length_append] at bankBound
  change (bankKeys c ctl.roles.retired.val).card=old at oldCount
  rw [oldCount] at bankBound
  have sum:=splitBank c bg.val
  change c.cells.support.card≤(bankKeys c ctl.roles.live.val).card+(bankKeys c bg.val).card+old+(bankKeys c snapshotBank).card+3*(z.edits.length+ar.length) at bankBound
  change (bankKeys c snapshotBank).card+3*(z.edits.length+1)+16≤600*(1+nAt k σ op) at worker
  exact ⟨head,ticks,headLen,time.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ qSmall) _),ep,inp,out,invar,wfEnd,peak,by dsimp only [O];omega⟩
