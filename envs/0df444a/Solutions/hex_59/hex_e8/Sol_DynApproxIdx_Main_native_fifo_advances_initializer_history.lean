-- Prove2me | solution 1 for DynApproxIdx.Main.native_fifo_advances_initializer_history
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T20:24:58.798908+00:00
-- url     : https://prove2.me/submissions/0a4e2d4c-1c1d-4cec-bcc8-7f99127dc35f

import Definitions.hex_48.hex_8e.Def_DynApproxIdx_Main_NativePhaseBoundary
import Theorems.hex_98.hex_e2.Thm_DynApproxIdx_Main_native_fifo_observed_initializer_interval
import Theorems.hex_c5.hex_6b.Thm_DynApproxIdx_Main_native_fifo_half_phase_progress
import Theorems.hex_fe.hex_d3.Thm_DynApproxIdx_Main_native_fifo_round_credit

open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.NativeFIFO DynApproxIdx.Main.NativeFIFO.SnapshotArenas

private theorem joinRun {w : ℕ} (R : Program) (η : ℕ→BitVec w) (c : Config w) (a b : ℕ) :
    run R η c (a+b)=run R η (run R η c a) b:=by
  change (step R η)^[a+b] c=_;rw [Nat.add_comm a b,Function.iterate_add_apply];rfl
private theorem blockedFixed {w : ℕ} (R : Program) (η : ℕ→BitVec w) (c : Config w) (done:IsCompleted R c) (n) : run R η c n=c:=by
  obtain ⟨⟨j,h⟩,inp⟩:=done;have imm:step R η c=c:=by simp [step,h,inp]
  induction n with
  | zero=>rfl
  | succ n ih=> rw [joinRun,ih];exact imm
private theorem deadRunning {w : ℕ} (R : Program) (c : Config w) (done:IsCompleted R c) : ¬jobRunning R c:=by
  obtain ⟨⟨r,h⟩,i⟩:=done;simp [jobRunning,h,i]
private theorem fromFinite {w : ℕ} (R : Program) (η : ℕ→BitVec w) (c : Config w) (j : ℕ) (ret:∃ y,complete R η c=some y) :
    ∃ z,complete R η (run R η c j)=some z:=by
  classical
  have original:∃i,IsCompleted R (run R η c i):=by
    obtain ⟨y,h⟩:=ret;by_contra never;rw [show complete R η c=none from dif_neg never] at h;cases h
  obtain ⟨i,done⟩:=original
  have later:∃a,IsCompleted R (run R η (run R η c j) a):=by
    refine ⟨i,?_⟩;rw [←joinRun,Nat.add_comm,joinRun,blockedFixed R η _ done];exact done
  exact ⟨_,dif_pos later⟩
private theorem firstComplete {w : ℕ} (R : Program) (η : ℕ→BitVec w) (c : Config w) (n : ℕ)
    (live:∀i<n,jobRunning R (run R η c i)) (done:IsCompleted R (run R η c n)):
    complete R η c=some (run R η c n):=by
  classical
  have f:∃i,IsCompleted R (run R η c i):=⟨n,done⟩
  have eq:Nat.find f=n:=by
    have le:=Nat.find_min' f done
    by_contra diff;exact deadRunning R _ (Nat.find_spec f) (live _ (by omega))
  unfold complete;rw [dif_pos f,eq]
private theorem joinLive {w : ℕ} (R : Program) (η : ℕ→BitVec w) (c : Config w) (a b : ℕ)
    (pre:∀i<a,jobRunning R (run R η c i)) (post:∀i<b,jobRunning R (run R η (run R η c a) i)) :
    ∀i<a+b,jobRunning R (run R η c i):=by
  intro i hi;by_cases small:i<a
  · exact pre i small
  · obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le (by omega : a ≤ i)
    rw [joinRun];exact post d (by omega)
private theorem inputShort {w : ℕ} (R : Program) (η : ℕ→BitVec w) (c : Config w) (n : ℕ) :
    (run R η c n).input.length ≤ c.input.length:=by
  have move (s : Config w):(step R η s).input.length ≤ s.input.length:=by
    cases h:R[s.pc]? with
    | none=>simp [step,h]
    | some op=>cases op <;>simp [step,h,Config.assign] <;>split <;>simp_all
  induction n with
  | zero=>exact le_rfl
  | succ n ih=>rw [joinRun];exact (move _).trans ih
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

private theorem serveOpen {w} (R : Program) (cap slice : ℕ) (L : BankProgram) (loc : Label→ℕ)
    (link : ∀ l i,i<(block R cap slice loc l).length → L[loc l+i]?=(block R cap slice loc l)[i]?) (c : BankConfig w) (pc:c.cpu.pc=loc .serve) :
    ¬BankCompleted L c:=by
  rintro ⟨⟨j,h⟩,_⟩;have op:L[loc .serve]?=some (.core (.sub Reg.tmp Reg.service Reg.one)):=link .serve 0 (by change 0<7;decide)
  rw [pc,op] at h;cases h

theorem solution (core : StreamingJobStepSpec) (linked : LinkedProgramSpec) (scan : OracleScanSpec) (R : Program) (cap : ℕ) (flush : Flushes cap)
    (slice k : ℕ) (σ : List Op) (last op w : ℕ) (ω v : ℕ→BitVec w) (ctl : ReplayController) (past : List Op) :
    let L:=program R cap slice;let loc:=address R cap slice;let seen:=fun r=>(virtualLanes (oracle R cap slice k σ last w) (initialCursor w k) v r).seen
    let tick:=hostTick L (σ.map Op.words) last ω;let reach:=fun c:BankConfig w=>∃ t,tick^[t] (initialCursor w k)=⟨op,c⟩
    let id:=(backgroundScript k σ op).tag;let η:=laneWords id v;let size:=ctl.baseSize;let initial:=initConfig w [k,size];let used:=ctl.age*slice;let svc:=ctl.quota cap;let bg:=ctl.roles.background
    DemandMatches (demand R cap slice k σ last w) ω v → 2 ≤ size →
    ∀c:BankConfig w,reach c → c.cpu.pc=loc .initSlice → c.cpu.input=[] → c.cpu.mem Reg.one=1 → c.cpu.mem Reg.zero=0 →
    c.cpu.mem Reg.initQuota=BitVec.ofNat w slice → c.cpu.mem Reg.service=BitVec.ofNat w svc → c.cpu.mem Reg.background=BitVec.ofNat w bg.val →
    max 6 (max slice svc) < 2^(w-1) → InitializerAt R k size slice ctl.age η bg id seen past c →
    ((∃z,complete R η initial=some z) ∨ ∃j,BankCompleted L (bankRun L ω c j)) →
    ∃ (n : ℕ) (finish : Bool) (t : ℕ), n ≤ t ∧ t ≤ (n+1)*(R.length+48) ∧ let d:=bankRun L ω c t
      d.cpu.pc=loc (if finish then .serve else .sweep) ∧ (finish=false → svc=0) ∧ d.cpu.mem Reg.initReady=(if finish then 1 else 0) ∧
      InitializerAt R k size slice (ctl.age+1) η bg id seen past d ∧
      (∀b≠bg.val,∀a,d.cells (b,a)=c.cells (b,a)) ∧ (∀ r,2 ≤ r → (r<16 ∨ 22 ≤ r) → r∉([24,103,104,105,106,107,108]:List ℕ) →
        (r<sourceMarks R bg ∨ sourceMarks R bg+R.length ≤ r) → d.cpu.mem r=c.cpu.mem r) ∧
      d.cpu.input=[] ∧ d.cpu.output=c.cpu.output ∧ (∀ j≠id,seen d.cpu.coinPos j=seen c.cpu.coinPos j) ∧ reach d ∧
      (∀ N,IsCompleted R (run R η initial N) → N ≤ History.first size*slice → n ≤ slice) ∧
      ∀j ≤ t,¬BankCompleted L (bankRun L ω c j) ∧
        ((bankRun L ω c j).cells.support.card ≤ c.cells.support.card ∨ ∃i ≤ n,
          ((bankRun L ω c j).cells.support.card:ℕ∞) ≤ (otherBankCells c bg.val:ℕ∞)+usedCells (run R η initial (used+i))+1) :=by
  classical
  intro L loc seen tick reach id η size initial used svc bg paired minSize c rc pc empty one zero quo credit role width prior fin
  have law:=(native_fifo_half_phase_progress cap flush ctl minSize).1.2.2
  change 0<svc ↔ History.first size ≤ ctl.age+1 at law
  rcases prior with ⟨unready,early,noEdits,running,bank,short,saved⟩|⟨ready,N,nrun,ndone,nready,x,xstate,xdone,xb⟩
  · let old:=run R η initial used
    have can:(∃y,complete R η old=some y) ∨ ∃j,BankCompleted L (bankRun L ω c j):=fin.imp (fromFinite R η initial used) (fun a=>a)
    obtain ⟨n,finishes,live,budget,result,t,lb,ub,atD,sv,fl,m,b,others,regs,inp,out,pos,count,bystanders,rd,peak⟩:=native_fifo_observed_initializer_interval core linked scan R cap slice k σ last op w ω v paired c old slice svc bg rc pc one zero empty unready quo credit role width saved bank.1 bank.2.1 bank.2.2 can
    let d:=bankRun L ω c t
    let y:=run R η old n
    have yy:run R η initial (used+n)=y:=joinRun R η initial used n
    have allRun:∀i<used+n,jobRunning R (run R η initial i):=joinLive R η initial used n running live
    have charged (N : ℕ) (closed:IsCompleted R (run R η initial N)) (cheap:N ≤ History.first size*slice):n ≤ slice:=by
      by_cases good:n ≤ slice
      · exact good
      have positive:0<svc:=budget.resolve_left good
      have hit:History.first size=ctl.age+1:=by have yes:=law.mp positive;omega
      have upper:used+n ≤ N:=by by_contra bad;exact deadRunning R _ closed (allRun N (by omega))
      rw [hit,Nat.succ_mul] at cheap;change ctl.age*slice+n ≤ N at upper;omega
    refine ⟨n,finishes,t,lb,ub,atD,?_,fl,?_,others,regs,inp,out,bystanders,rd,charged,?_⟩
    · intro h;subst finishes;exact result.2
    · cases finishes with
      | false=>
        change n=slice ∧ svc=0 at result;obtain ⟨rfl,z⟩:=result
        have before:ctl.age+1 < History.first size:=by by_contra no;have h:=law.mpr (by omega);omega
        have next:(ctl.age+1)*n=used+n:=Nat.succ_mul _ _
        left;refine ⟨fl,before,noEdits,?_,?_,?_,?_⟩
        · rw [next];exact allRun
        · rw [next,yy];exact ⟨m,b,count⟩
        · rw [next,yy];exact (inputShort R η old n).trans short
        · rw [next,yy];exact sv rfl
      | true=>
        change ¬(slice ≤ n ∧ svc=0) ∧ IsCompleted R y at result
        have ready':PhaseSlicing.ready (History.first size) slice (used+n) (ctl.age+1)=true:=by
          unfold PhaseSlicing.ready;apply decide_eq_true
          by_cases service:0<svc
          · exact Or.inl (law.mp service)
          · right;have a:n<slice:=by have h:=result.1;omega
            rw [Nat.succ_mul];change ctl.age*slice+n < ctl.age*slice+slice;omega
        have done:IsCompleted R (run R η initial (used+n)):=yy ▸ result.2
        have state:complete R η initial=some y:=by rw [←yy];exact firstComplete R η initial _ allRun done
        right;refine ⟨fl,used+n,allRun,done,ready',y,?_,result.2,m,b,count⟩
        rw [noEdits];unfold stateAt;rw [show initConfig w [k,size]=initial from rfl,state];rfl
    · intro j hj;obtain ⟨nb,i,hi,sp⟩:=peak j hj
      exact ⟨nb,Or.inr ⟨i,hi,by rw [joinRun];exact sp⟩⟩
  · obtain ⟨t,price,atD,regs,cells,inp,out,pos,space⟩:=(native_fifo_round_credit linked R cap slice w ω).2 c pc ready one (by omega)
    let d:=bankRun L ω c t
    have endOpen:=serveOpen R cap slice L loc (linked R cap slice).2 d atD
    have pastReady:PhaseSlicing.ready (History.first size) slice N (ctl.age+1)=true:=by
      change decide (_ ∨ _)=true at nready ⊢
      have old:=of_decide_eq_true nready;apply decide_eq_true;rw [Nat.succ_mul];omega
    have flag:d.cpu.mem Reg.initReady=1:=(regs _ (by decide)).trans ready
    have m:SourcePCMarks d (sourceMarks R bg) R.length x.pc:=by
      intro i hi;have high:128 ≤ sourceMarks R bg:=by simp [sourceMarks]
      exact (regs _ (by change _≠24;omega)).trans (xb.1 i hi)
    have rep:LaneBank R bg seen id d x:=⟨m,fun i=>by change (bankRun L ω c t).cells (bg.val,i)=_;rw [cells];exact xb.2.1 i,by change seen (bankRun L ω c t).cpu.coinPos id=_;rw [pos];exact xb.2.2⟩
    have reached:reach d:=by obtain ⟨a,prior⟩:=rc;exact ⟨t+a,hostMoves L (σ.map Op.words) last ω (initialCursor w k) a op c prior t endOpen⟩
    refine ⟨0,true,t,Nat.zero_le _,by omega,atD,by simp,flag,Or.inr ⟨flag,N,nrun,ndone,pastReady,x,xstate,xdone,rep⟩,?_,?_,inp.trans empty,out,?_,reached,fun _ _ _=>Nat.zero_le _,?_⟩
    · intro b _ a;exact congrArg (fun z=>z (b,a)) cells
    · intro r _ _ nr _;apply regs;simp at nr;exact nr.1
    · intro b _;rw [pos]
    · intro j hj;exact ⟨noEarly L ω c t endOpen j hj,Or.inl (space j hj)⟩
