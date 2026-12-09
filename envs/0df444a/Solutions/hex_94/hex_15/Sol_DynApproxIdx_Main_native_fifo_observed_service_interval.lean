-- Prove2me | solution 1 for DynApproxIdx.Main.native_fifo_observed_service_interval
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T20:10:56.50369+00:00
-- url     : https://prove2.me/submissions/068384da-8b86-4e9c-8663-549560356ae8

import Theorems.hex_aa.hex_56.Thm_DynApproxIdx_Main_native_fifo_service_batch
import Theorems.hex_c1.hex_21.Thm_DynApproxIdx_Main_native_fifo_service_source_returns
import Theorems.hex_df.hex_83.Thm_DynApproxIdx_Main_native_fifo_service_dispatch
import Definitions.hex_19.hex_9f.Def_DynApproxIdx_Main_NativeBatchLane
import Theorems.hex_31.hex_96.Thm_DynApproxIdx_Main_native_fifo_matched_job_coins
import Theorems.hex_ec.hex_f6.Thm_DynApproxIdx_Main_native_fifo_source_job_progress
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

private theorem sumFeeds {w : ℕ} (R : Program) (η : ℕ→BitVec w) (start : Option (Config w)) (xs ys : List (List ℕ)) :
    stateFrom R η start (xs++ys)=stateFrom R η (stateFrom R η start xs) ys :=by
  induction xs generalizing start with
  | nil=>cases start <;>rfl
  | cons x xs ih=>cases start with
    | none=>cases ys <;>rfl
    | some c=>exact ih (complete R η (feed c x))
private theorem sourceSucc {w : ℕ} (R : Program) (η : ℕ→BitVec w) (inp : List ℕ) (ops : List (List ℕ)) (j : ℕ) (o : List ℕ)
    (hit:ops[j]?=some o) : stateAt R η inp ops (j+1)=(stateAt R η inp ops j).bind (fun c=>complete R η (feed c o)) :=by
  obtain ⟨bound,same⟩:=List.getElem?_eq_some_iff.mp hit
  unfold stateAt;rw [List.take_succ_eq_append_getElem bound,sumFeeds,same]
  cases stateFrom R η (complete R η (initConfig w inp)) (ops.take j) with
  | none=>rfl
  | some d=>simp only [Option.bind_some,stateFrom];cases complete R η (feed d o) <;>rfl
private theorem sourceFixed {w : ℕ} (R : Program) (η : ℕ→BitVec w) (s : Config w)
    (fixed : step R η s=s) (n : ℕ) : run R η s n=s := by
  induction n with
  | zero=>rfl
  | succ n ih=>change (step R η)^[n+1] s=s;rw [Function.iterate_succ_apply'];change step R η (run R η s n)=s;rw [ih,fixed]

private theorem failed {w : ℕ} (R : Program) (v : Config w) (nr : ¬jobRunning R v) (nb : ¬IsCompleted R v) :
    R[v.pc]?=none ∨ R[v.pc]?=some .halt := by
  cases h:R[v.pc]? with
  | none=>exact Or.inl rfl
  | some op=>
    cases op with
    | halt=>exact Or.inr rfl
    | read i=>
      have empty:v.input=[]:=by simpa [jobRunning,h] using nr
      exact (nb ⟨⟨i,h⟩,empty⟩).elim
    | _=>simp [jobRunning,h] at nr

private theorem sourceBefore {w : ℕ} (R : Program) (η : ℕ→BitVec w) (s : Config w) (n : ℕ)
    (finish : IsCompleted R (run R η s n)) (early : ∀ i < n,¬IsCompleted R (run R η s i)) :
    ∀ i < n,jobRunning R (run R η s i) := by
  intro i hi
  by_contra fail
  obtain ⟨r,hr⟩:=Nat.exists_eq_add_of_le hi.le
  have st:=failed R _ fail (early i hi)
  have fixed:step R η (run R η s i)=run R η s i := by
    rcases st with outside|halt
    · simp [step,outside]
    · simp [step,halt]
  have same:run R η s n=run R η s i := by
    rw [hr];change (step R η)^[i+r] s=_
    rw [Nat.add_comm i r,Function.iterate_add_apply]
    exact sourceFixed R η _ fixed r
  exact early i hi (same▸finish)


private theorem cleared {w} (f : (ℕ×ℕ) →₀ BitVec w) (a : ℕ) (key : ℕ×ℕ) :
    queueWrite f queueBank a default key=0 ∨ queueWrite f queueBank a default key=f key := by
  simp only [queueWrite,Finsupp.update_apply]
  split <;> first | exact Or.inl rfl | skip
  split <;> first | exact Or.inl rfl | skip
  split <;> first | exact Or.inl rfl | exact Or.inr rfl

private theorem dispatchFrame {w} {loc} {c d : BankConfig w} {bg : Fin 3} {q i limit s n h tail}
    (act : Dispatch loc c d bg q i limit s n h tail) :
    (∀ b,b∉([4,5,6]:List ℕ) → ∀a,d.cells (b,a)=c.cells (b,a)) ∧
    otherBankCells d bg.val≤otherBankCells c bg.val ∧
    ∀ r,r∉([16,17,18,20,21,24,25,64,68,69,70,98,109]:List ℕ) → d.cpu.mem r=c.cpu.mem r := by
  obtain ⟨_,cells,_,_,regs⟩:=act
  refine ⟨?_,?_,regs⟩
  · intro b allowed a;rw [cells];split
    · simp [queueWrite,queueBank,Finsupp.update_apply] at allowed ⊢;simp_all
    · rfl
  · apply Finset.card_le_card;intro key mem
    obtain ⟨nonzero,away⟩:=Finset.mem_filter.mp mem
    refine Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr ?_,away⟩
    have hd:= Finsupp.mem_support_iff.mp nonzero
    rw [cells] at hd
    split at hd
    · rcases cleared c.cells h key with z|eq
      · exact False.elim (hd z)
      · rwa [eq] at hd
    · exact hd

private theorem atSweep (L : BankProgram) (loc : Label→ℕ) (R : Program) (cap slice : ℕ)
    (link : ∀ l i,i<(block R cap slice loc l).length → L[loc l+i]?=(block R cap slice loc l)[i]?) :
    L[loc .sweep]?=some (copy (Reg.retireBase+2) Reg.sweepQuota) := link .sweep 0 (by change 0<6;decide)

private theorem beforeRead {w : ℕ} (L : BankProgram) (ω : ℕ→BitVec w) (c : BankConfig w) (N h : ℕ)
    (completed:BankCompleted L (bankRun L ω c N)) (free:¬BankCompleted L (bankRun L ω c h)) : h≤N :=by
  by_contra! hgt
  exact noEarly L ω c h free N hgt.le completed
theorem solution (core : StreamingJobStepSpec) (jobs : StreamingJobRunSpec) (linked : LinkedProgramSpec) (scan : OracleScanSpec)
    (R : Program) (cap slice k s : ℕ) (σ : List Op) (last op w : ℕ) (ω v : ℕ→BitVec w)
    (bg : Fin 3) (O : ℕ) (base : BankConfig w) (plan : List Op) :
    let L:=program R cap slice;let loc:=address R cap slice;let ask:=oracle R cap slice k σ last w;let init:=initialCursor w k
    let seen:=fun r=>(virtualLanes ask init v r).seen;let tick:=hostTick L (σ.map Op.words) last ω
    let reach:=fun c:BankConfig w=>∃r,tick^[r] init=⟨op,c⟩;let id:=(backgroundScript k σ op).tag;let η:=laneWords id v
    let lane:=ServiceBatch.Lane R η k s plan bg id O seen reach base
    6<2^(w-1) → DemandMatches (pairedLaneDemand ask init) ω v →
    ∀ (text : List ℕ) (q h : ℕ) (z : DeferredQueue) (arrivals prior : List Op) (c : BankConfig w),
      ServiceBatch.Ready k text bg c z.cursor h q (z.edits++arrivals) → c.cpu.pc=loc .serve →
      max 2 (max q (max z.cursor (max (snapshotJobs k text) (h+(z.edits++arrivals).length))))<2^(w-1) →
      lane prior c → (∃ h,BankCompleted L (bankRun L ω c h)) → prior++z.issue k text q arrivals <+: plan →
      let issued:=z.issue k text q arrivals;let next:=z.next (snapshotJobs k text) q arrivals
      ∃ t, let d:=bankRun L ω c t
        d.cpu.pc=loc .sweep ∧ d.cpu.input=[] ∧ d.cpu.output=c.cpu.output ∧ lane (prior++issued) d ∧
        ServiceBatch.Ready k text bg d next.cursor (h+((z.edits++arrivals).length-next.edits.length)) (q-issued.length) next.edits ∧
        (∀j≤t,¬BankCompleted L (bankRun L ω c j)) ∧ ∃ n,BankCompleted L (bankRun L ω d n) := by

  classical
  intro L loc ask init seen tick reach id η lane fit matched text q h z arrivals prior c wf pc wide inv later admitted issued nextQ
  obtain ⟨H,readH⟩:=later
  let B:=((List.range (H+1)).map (fun i=>(bankRun L ω c i).cells.support.card)).sum
  have maxSpace (i : ℕ) (hi:i≤H) : (bankRun L ω c i).cells.support.card≤B :=by
    apply List.single_le_sum (fun x _=>Nat.zero_le x)
    exact List.mem_map.mpr ⟨i,List.mem_range.mpr (by omega),rfl⟩
  let P:=fun (pr:List Op) (v:BankConfig w)=>lane pr v ∧ ∃ a≤H,bankRun L ω c a=v
  have returns:ServiceBatch.JobReturns L loc ω bg H B plan P :=by
    intro pr u d o ok good p0 trip stage inp out coins pc edit header
    obtain ⟨inv,entry,_,fromEntry⟩:=good
    obtain ⟨q,i,lim,size,n,h,tail,act⟩:=stage
    obtain ⟨banks,space,regs⟩:=dispatchFrame act
    obtain ⟨x,atX,closedX,marked,data,count⟩:=inv.source
    obtain ⟨suffix,whole⟩:=ok
    have item : plan[pr.length]?=some o := by rw [←whole,List.append_assoc];simp
    have wordItem : (plan.map Op.words)[pr.length]?=some o.words := by simp [List.getElem?_map,item]
    let start:=feed x o.words
    have high:128 ≤ sourceMarks R bg:=by simp [sourceMarks]
    have markD : SourcePCMarks d (sourceMarks R bg) R.length start.pc:=by
      intro j hj;exact (regs _ (by simp;omega)).trans (marked j hj)
    have allowBg:bg.val∉([4,5,6]:List ℕ):=by simp;omega
    have dataD : ∀j,d.cells (bg.val,j)=start.mem j:=fun j=>(banks _ allowBg j).trans (data j)
    have one: d.cpu.mem Reg.one=1:=(regs _ (by decide)).trans inv.one
    have zero:d.cpu.mem Reg.zero=0:=(regs _ (by decide)).trans inv.zero
    have cnt:seen d.cpu.coinPos id=start.coinPos:=coins ▸ count
    have empty:d.cpu.input=[]:=inp.trans inv.input
    have raw:d.cpu.input.length+1<2^(w-1):=by rw [empty];change 1<_;omega
    have lk:= (linked R cap slice).2
    have openD:¬BankCompleted L d:=by
      have hd : L[loc (.jobImage bg)]?=some (.core (.sub 19 21 4)):=lk (.jobImage bg) 0 (by simp [block,JobLayout.code,JobLayout.pre])
      rintro ⟨⟨r,h⟩,_⟩;rw [pc,hd] at h;cases h
    have rd:reach d:=by
      obtain ⟨dur,_,eq⟩:=trip;obtain ⟨b,hb⟩:=inv.reached
      exact ⟨dur+b,eq ▸ hostMoves L _ last ω init b op u hb dur (eq ▸ openD)⟩
    have route:=(native_fifo_matched_job_coins linked scan core R cap slice k σ last op 2 bg w ω v matched d start o.words rd
      (by omega) raw pc one zero markD (header x) dataD cnt).2 (by decide)
    obtain ⟨dispatchTicks,_,toD⟩:=trip
    have startD:bankRun L ω c (entry+dispatchTicks)=d:=by rw [runAdd,fromEntry,toD]
    have progress:=native_fifo_source_job_progress linked core jobs R cap slice bg false w ω η d start o.words (by omega) raw pc one zero markD (header x) dataD route.1
    have idx:entry+dispatchTicks≤H:=beforeRead L ω c H _ readH (startD ▸ openD)
    have tailRead:BankCompleted L (bankRun L ω d (H-(entry+dispatchTicks))):=by
      have hrs:H=(entry+dispatchTicks)+(H-(entry+dispatchTicks)):=by omega
      rw [hrs,runAdd,startD] at readH;exact readH
    have fin:∃n,IsCompleted R (run R η start n):=by
      by_contra! none
      exact progress.2 none _ tailRead
    let N:=Nat.find fin
    have closed:IsCompleted R (run R η start N):=Nat.find_spec fin
    have early:∀ j<N,¬IsCompleted R (run R η start j):=fun _ h=>Nat.find_min fin h
    have running:=sourceBefore R η start N closed early
    have ended:complete R η start=some (run R η start N):=dif_pos fin
    obtain ⟨t,_,time,pout,emp,hidden,used,marks,newBank,frame,file,peak⟩:=progress.1 N closed early
    let e:=bankRun L ω d t
    let y:=run R η start N
    have seenY : seen e.cpu.coinPos id=y.coinPos ∧ ∀j≠id,seen e.cpu.coinPos j=seen d.cpu.coinPos j := by
      obtain ⟨u,_,_,_,_,_,_,_,pos,ct,rest⟩:=route.2 N running
      change e.cpu.coinPos=_ at used
      change (bankRun L ω d u).cpu.coinPos=d.cpu.coinPos+(y.coinPos-start.coinPos) at pos
      change e.cpu.coinPos=d.cpu.coinPos+(y.coinPos-start.coinPos) at used
      rw [used,←pos];exact ⟨ct,rest⟩
    have other:otherBankCells d bg.val≤O:=space.trans inv.others
    have eOther:otherBankCells e bg.val=otherBankCells d bg.val := by
      unfold otherBankCells;congr 1;ext key;by_cases eq:key.1=bg.val
      · simp [eq]
      · simp [eq,Finsupp.mem_support_iff,show e.cells key=d.cells key from frame _ eq _]
    have eReach:reach e:=by obtain ⟨b,hb⟩:=rd;exact ⟨t+b,hostMoves L _ last ω init b op d hb t (peak t le_rfl).1⟩
    have oneE:e.cpu.mem Reg.one=d.cpu.mem Reg.one:=file _ (by decide) (by decide) (Or.inl (by change 4<_;omega))
    have zeroE:e.cpu.mem Reg.zero=d.cpu.mem Reg.zero:=file _ (by decide) (by decide) (Or.inl (by change 5<_;omega))
    have stable:Lane R η k s plan bg id O seen reach base (pr++[o]) e := by
      refine ⟨eReach,emp,oneE.trans one,zeroE.trans zero,eOther ▸ other,?_,?_,?_,?_⟩
      · intro b ne outside j;exact (frame b ne j).trans ((banks b outside j).trans (inv.banks b ne outside j))
      · intro r hr range skip zone
        exact (file r hr range zone).trans ((regs r (by simp at skip ⊢;omega)).trans (inv.regs r hr range skip zone))
      · intro j ne;rw [seenY.2 j ne,coins];exact inv.coins j ne
      · refine ⟨y,?_,closed,marks,newBank,seenY.1⟩
        simp only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add,sourceSucc R η [k,s] _ _ _ wordItem,atX,Option.bind_some];exact ended

    have endE:bankRun L ω c (entry+dispatchTicks+t)=e:=by rw [runAdd,startD]
    have before:entry+dispatchTicks+t≤H:=beforeRead L ω c H _ readH (endE ▸ (peak t le_rfl).1)
    have cells:e.cells.support.card≤B:=endE ▸ maxSpace _ before
    refine ⟨t,by omega,pout,⟨stable,_,before,endE⟩,emp.trans empty.symm,?_,?_,oneE,zeroE,?_,cells,?_⟩
    · simpa using hidden
    · intro r lo hi;exact file _ (by omega) (Or.inr lo) (Or.inl (by omega))
    · intro b hb j;exact frame _ (by omega) j
    · intro j hj
      have small:=maxSpace (entry+dispatchTicks+j) (by omega)
      rw [runAdd,startD] at small;omega

  have P0:P prior c:=⟨inv,0,Nat.zero_le _,rfl⟩
  have space:c.cells.support.card≤B:=maxSpace 0 (Nat.zero_le _)
  obtain ⟨t,_,p,empty,out,nextReady,⟨x,priorInv,cells,coin,input,output,regs⟩,peak⟩:=
    native_fifo_service_batch.2 (native_fifo_service_dispatch linked) R cap slice w ω k text bg plan P H B
      returns q h z arrivals prior c wf pc wide P0 inv.input space admitted
  have priorLane:=priorInv.1
  let d:=bankRun L ω c t
  have op0:L[loc .sweep]?=some (copy (Reg.retireBase+2) Reg.sweepQuota) := atSweep L loc R cap slice (linked R cap slice).2
  have openD:¬BankCompleted L d:=by rintro ⟨⟨r,h⟩,_⟩;change d.cpu.pc=loc .sweep at p;rw [p,op0] at h;cases h
  have rd:reach d:=by obtain ⟨b,hb⟩:=inv.reached;exact ⟨t+b,hostMoves L _ last ω init b op c hb t openD⟩
  have fresh:lane (prior++issued) d := by
    refine ⟨rd,empty,(regs _ (by decide)).trans priorLane.one,(regs _ (by decide)).trans priorLane.zero,?_,?_,?_,?_,?_⟩
    · unfold otherBankCells;change d.cells=x.cells at cells;rw [cells];exact priorLane.others
    · intro b hb skip j;change d.cells=x.cells at cells;rw [cells];exact priorLane.banks b hb skip j
    · intro r low normal skip outside;exact (regs _ (by simp at skip;exact skip.1)).trans (priorLane.regs r low normal skip outside)
    · intro j ne;change d.cpu.coinPos=x.cpu.coinPos at coin;rw [coin];exact priorLane.coins j ne
    · obtain ⟨y,atY,closed,marks,bank,count⟩:=priorLane.source
      refine ⟨y,atY,closed,?_,?_,?_⟩
      · intro j hj;exact (regs _ (by unfold sourceMarks Reg.tmp;omega)).trans (marks j hj)
      · intro j;change d.cells=x.cells at cells;rw [cells];exact bank j
      · change d.cpu.coinPos=x.cpu.coinPos at coin;rw [coin];exact count
  have no:=noEarly L ω c t openD
  have ht:=beforeRead L ω c H t readH openD
  have tailRead:BankCompleted L (bankRun L ω d (H-t)):=by
    have sum:H=t+(H-t):=by omega
    rw [sum,runAdd] at readH;exact readH
  exact ⟨t,p,empty,out,fresh,nextReady,no,_,tailRead⟩
