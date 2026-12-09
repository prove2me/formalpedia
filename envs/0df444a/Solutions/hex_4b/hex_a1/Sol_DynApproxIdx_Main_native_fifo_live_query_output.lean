-- Prove2me | solution 1 for DynApproxIdx.Main.native_fifo_live_query_output
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T18:41:07.459057+00:00
-- url     : https://prove2.me/submissions/98e14300-d310-4b52-9fbc-bda6dd222834

import Definitions.hex_25.hex_9a.Def_DynApproxIdx_Main_NativeReplayTrace

open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.NativeFIFO
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

namespace TailAudit

open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.NativeFIFO
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private def permits (D : ℕ→Prop) : BankInstr→Prop
  | .core (.jmp pc) | .core (.bltz _ pc) => D pc
  | .core (.write _) => False
  | _ => True
private def transfer : BankInstr→Bool | .core (.jmp _) | .core .halt | .core (.read _) =>true | _=>false
private def flow (D : ℕ→Prop) (xs : BankProgram) : Prop:=∀ o∈xs,permits D o
private def ends (xs : BankProgram) : Prop:=∀ cmd,xs.getLast?=some cmd → transfer cmd=true
@[simp] private theorem noNone (D : ℕ→Prop) : flow D []:= by intro _;simp
@[simp] private theorem noCons (D : ℕ→Prop) (o : BankInstr) (xs : BankProgram) : flow D (o::xs) ↔ permits D o ∧ flow D xs:=List.forall_mem_cons
@[simp] private theorem noAppend (D : ℕ→Prop) (xs ys : BankProgram) : flow D (xs++ys) ↔ flow D xs ∧ flow D ys:=List.forall_mem_append
private theorem flowFlat {α : Type} (D : ℕ→Prop) (xs : List α) (f : α→BankProgram) (h:∀ i∈xs,flow D (f i)) : flow D (xs.flatMap f):=by
  intro o ho;obtain ⟨i,hi,yes⟩:=List.mem_flatMap.mp ho;exact h i hi o yes
@[simp] private theorem flowLoad (D : ℕ→Prop) (dst n : ℕ) : flow D (loadNat dst n):=by
  rw [loadNat,noCons];refine ⟨trivial,flowFlat D _ _ ?_⟩
  intro t _;split <;>simp [permits,inc]
@[simp] private theorem flowMark (D : ℕ→Prop) (base size : ℕ) : flow D (mark base size):=by
  intro o ho;obtain ⟨i,_,rfl⟩:=List.mem_map.mp ho;split <;>trivial
private theorem flowOffset (D : ℕ→Prop) (idx : ℕ) (o : BankInstr) : permits D (o.offsetRegs idx) ↔ permits D o := by
  cases o with
  | core cmd=>cases cmd <;>rfl
  | _=>rfl
@[simp] private theorem flowShift (D : ℕ→Prop) (xs : BankProgram) (r : ℕ) : flow D (xs.map (BankInstr.offsetRegs r)) ↔ flow D xs :=by
  unfold flow; simp [flowOffset]
private theorem coreData (D : ℕ→Prop) (o : BankDataOp) (b : ℕ) : flow D (o.block b):=by
  cases o with
  | binary cmd i j k=>cases cmd <;>simp [BankDataOp.block,BankALU.code,permits]
  | _=>simp [BankDataOp.block,permits]
private theorem dataStep (D : ℕ→Prop) (v : VirtualStep) (b p : ℕ) (ret : ℕ→ℕ) (blocked stuck : ℕ) (ready : Bool)
    (hr:∀ a,D (ret a)) (hb:D blocked) (hs:D stuck) : flow D (v.block b p ret blocked stuck ready false):=by
  cases v with
  | data o=>simp [VirtualStep.block,coreData,permits,hr]
  | input i=>cases ready <;>simp [VirtualStep.block,permits,hb,hr]
  | _=>simp [VirtualStep.block,permits,hr,hb,hs]
private theorem pickAllowed (D : ℕ→Prop) (i : ℕ) (loc : Label→ℕ) (image : Fin 3→Label)
    (ok:∀ b,D (loc (image b))) : flow D (choose i loc image):=by simp [choose,neg,dec,jump,permits,ok]
private theorem resumeAllowed (D : ℕ→Prop) (a : CoroutineLayout) (n : ℕ) (v : VirtualStep)
    (inner : ∀ i<n+1+16*n,D (a.entry+i)) (ha:D a.advanced) (hc:D a.consumed) :
    ∀ j,D (a.resume n v j) := by
  intro j
  have atSlot (offset : ℕ) (bound:offset<16) (small:j<n) :D (a.body n j+offset) := by
    change D (a.entry+n+1+16*j+offset)
    rw [show a.entry+n+1+16*j+offset=a.entry+(n+1+16*j+offset) by omega]
    apply inner;omega
  by_cases small:j<n <;> cases hv:v.isInput <;>
    simp [CoroutineLayout.resume,CoroutineLayout.save,CoroutineLayout.saveRead,hv,small,ha,hc] <;> exact atSlot _ (by decide) small
private theorem corSlot (D : ℕ→Prop) (a : CoroutineLayout) (R : Program) (p i : ℕ) (hp:p<R.length)
    (inner : ∀ i<R.length+1+16*R.length,D (a.entry+i)) (ha:D a.advanced) (hc:D a.consumed) (hb:D a.blocked) (hs:D a.stuck)
    (hide:a.expose=false) : permits D (a.slot R p i) := by
  let n:=R.length
  let v:=VirtualStep.decode R[p]?
  have here (j : ℕ) (hj:j<16) : D (a.body n p+j):=by
    change D (a.entry+n+1+16*p+j);rw [show a.entry+n+1+16*p+j=a.entry+(n+1+16*p+j) by omega]
    apply inner;change n+1+16*p+j<n+1+16*n;change p<n at hp;omega
  have piece:=dataStep D v a.bank p (a.resume n v) (a.body n p+10) (a.body n p+12) a.ready
      (resumeAllowed D a n v inner ha hc) (here 10 (by decide)) (here 12 (by decide))
  unfold CoroutineLayout.slot
  split
  · trivial
  · split
    · rw [hide]
      change permits D ((v.block a.bank p (a.resume n v) (a.body n p+10) (a.body n p+12) a.ready false)[i-1]?.getD (.core .halt))
      cases h:(v.block a.bank p (a.resume n v) (a.body n p+10) (a.body n p+12) a.ready false)[i-1]? with
      | none=>trivial
      | some o=>exact piece o (List.mem_of_getElem? h)
    · repeat' first | split | exact ha | exact hc | exact hb | exact hs | trivial
private theorem corFlow (D : ℕ→Prop) (a : CoroutineLayout) (R : Program)
    (inner : ∀ i<R.length+1+16*R.length,D (a.entry+i)) (ha:D a.advanced) (hc:D a.consumed) (hb:D a.blocked) (hs:D a.stuck)
    (hide:a.expose=false) : flow D (a.code R) := by
  intro cmd hm
  obtain ⟨⟨j,bound⟩,rfl⟩:=List.mem_ofFn.mp hm
  dsimp only
  split
  · rename_i small
    change D (a.entry+R.length+1+16*j)
    rw [show a.entry+R.length+1+16*j=a.entry+(R.length+1+16*j) by omega];apply inner;omega
  · split
    · exact hs
    · apply corSlot D a R _ _ _ inner ha hc hb hs hide;omega
private theorem corEnds (a : CoroutineLayout) (R : Program) : ends (a.code R) :=by
  intro cmd h
  have length:(a.code R).length=R.length+1+16*R.length:=by simp [CoroutineLayout.code]
  rw [List.getLast?_eq_getElem?,length] at h
  simp only [CoroutineLayout.code,List.getElem?_ofFn,dif_pos (show R.length+1+16*R.length-1<R.length+1+16*R.length by omega),Option.some.injEq] at h
  subst cmd
  by_cases empty:R.length=0
  · simp [empty,transfer]
  · rw [if_neg (by omega),if_neg (by omega)]
    unfold CoroutineLayout.slot
    have last:(R.length+1+16*R.length-1-R.length-1)%16=15:=by omega
    rw [last];rfl
private theorem jobFlow (D : ℕ→Prop) (θ : JobLayout) (R : Program)
    (inner : ∀ i<(θ.code R).length,D (θ.entry+i)) (ha:D θ.advanced) (hc:D θ.consumed) (hb:D θ.blocked) (hs:D θ.stuck)
    (hide:θ.expose=false) : flow D (θ.code R) := by
  let n:=R.length;let sz:=n+1+16*n
  have size:(θ.code R).length=16+sz+sz:=by simp [JobLayout.code,show (θ.pre n).length=16 from rfl,CoroutineLayout.code,sz,n,JobLayout.pre,replayPayload];omega
  have preOk (i : ℕ) (hi:i<16):D (θ.entry+i):=inner i (by rw [size];omega)
  have img (r : Bool) (i : ℕ) (hi:i<sz):D ((θ.image n r).entry+i):=by
    change D (θ.entry+16+(if r then sz else 0)+i)
    rw [show θ.entry+16+(if r then sz else 0)+i=θ.entry+(16+(if r then sz else 0)+i) by omega]
    apply inner;rw [size];cases r <;>simp only [Bool.false_eq_true,if_false,if_true,Nat.add_zero] <;>omega
  have ie (r : Bool):D (θ.image n r).entry:=by simpa using img r 0 (by dsimp [sz];omega)
  rw [JobLayout.code,noAppend,noAppend]
  refine ⟨⟨?_,?_⟩,?_⟩
  · simp [JobLayout.pre,replayPayload,permits,preOk,ie,hc,n]
  all_goals apply corFlow D _ R (img _ ) ha (preOk 12 (by decide)) hb hs hide
private theorem jobEnds (θ : JobLayout) (R : Program) : ends (θ.code R):=by
  have nonempty:((θ.image R.length true).code R).getLast?.isSome = true := by simp [CoroutineLayout.code,List.getLast?_eq_getElem?,List.getElem?_ofFn]
  intro cmd h
  rw [JobLayout.code,List.getLast?_append] at h
  cases eq:((θ.image R.length true).code R).getLast? with
  | none =>rw [eq] at nonempty;cases nonempty
  | some last=>rw [eq] at h;have same:last=cmd:=Option.some.inj h;subst cmd;exact corEnds _ _ _ eq
private def regular : Label→Bool
  | .start | .waitInput | .edit | .editIns | .editDel | .pushEdit | .query | .runLive | .liveDone
  | .bootNext | .bootIns | .bootDel | .bootFinished | .liveImage _ => false
  | _=>true
private def region (R : Program) (cap slice : ℕ) (loc : Label→ℕ) (pc : ℕ) : Prop:=
  pc=loc .waitInput ∨ ∃ l,regular l=true ∧ ∃ i<(block R cap slice loc l).length,pc=loc l+i
private theorem inside (R : Program) (cap slice : ℕ) (loc : Label→ℕ) (l : Label) (j : ℕ)
    (ok:regular l=true) (bound:j<(block R cap slice loc l).length) : region R cap slice loc (loc l+j):=Or.inr ⟨l,ok,j,bound,rfl⟩
private theorem blockNonempty (R : Program) (cap slice : ℕ) (loc : Label→ℕ) (l : Label) : 0<(block R cap slice loc l).length := by
  cases l <;>simp [block,choose,sourceLayout,JobLayout.code,JobLayout.pre,CoroutineLayout.code,replayIngress,replayPayload,retirementBankCode,phaseClockCode,swapRegs,
    leafPrefix,writeNext,bgToJob,jobToBg,popQueue,pushQueue]
private theorem enter (R : Program) (cap slice : ℕ) (loc : Label→ℕ) (l : Label) (ok:regular l=true) :region R cap slice loc (loc l):=by
  simpa only [Nat.add_zero] using inside R cap slice loc l 0 ok (blockNonempty R cap slice loc l)
private theorem endJump (xs : BankProgram) (p : ℕ) :ends (xs++[.core (.jmp p)]) := by
  intro cmd h;simp [List.getLast?_append] at h;subst cmd;rfl
private theorem simpleEnds (R : Program) (cap slice : ℕ) (loc : Label→ℕ) (l : Label) (ok:regular l=true) : ends (block R cap slice loc l) := by
  cases l with
  | initImage | jobImage=>exact jobEnds _ _
  | workerImage=>exact corEnds _ _
  | start | waitInput | edit | editIns | editDel | pushEdit | query | runLive | liveDone | bootNext | bootIns | bootDel | bootFinished | liveImage=>cases ok
  | quotaFinish => exact endJump _ _
  | _=>
    intro cmd h
    simp [block,choose,BankInstr.offsetRegs,Instr.offsetRegs,phaseClockCode,swapRegs,jobToBg,bgToJob,
          popQueue,pushQueue,retirementBankCode,neg,dec,jump] at h
    subst cmd;rfl
private theorem staticFlow (R : Program) (cap slice : ℕ) (loc : Label→ℕ) (l : Label) (ok:regular l=true) : flow (region R cap slice loc) (block R cap slice loc l) := by
  let D:=region R cap slice loc
  have atEntry (l : Label) (yes:regular l=true) :D (loc l):=enter R cap slice loc l yes
  have atIndex (l : Label) (n : ℕ) (yes:regular l=true) (inBlock:n<(block R cap slice loc l).length):D (loc l+n):=inside R cap slice loc l n yes inBlock
  have wait:D (loc .waitInput):=Or.inl rfl
  change flow D (block R cap slice loc l)
  cases l with
  | start | waitInput | edit | editIns | editDel | pushEdit | query | runLive | liveDone | bootNext | bootIns | bootDel | bootFinished | liveImage=>cases ok
  | workerImage=>
    let cor:CoroutineLayout:=⟨loc .workerImage,workerMarks R,snapshotBank,loc .workTick,loc .trap,loc .workDone,loc .trap,false,false⟩
    change flow D (cor.code seededSnapshot)
    apply corFlow D cor seededSnapshot _ (atEntry .workTick rfl) (atEntry .trap rfl) (atEntry .workDone rfl) (atEntry .trap rfl) rfl
    intro i hi;apply atIndex .workerImage i rfl
    change i<(cor.code seededSnapshot).length
    simpa only [CoroutineLayout.code,List.length_ofFn] using hi
  | initImage b=>
    let θ:=sourceLayout R b (loc (.initImage b)) (loc .initTick) (loc .initDone) (loc .trap) false
    change flow D (θ.code R)
    apply jobFlow D θ R (atIndex (.initImage b) · rfl) (atEntry .initTick rfl) (atEntry .initTick rfl) (atEntry .initDone rfl) (atEntry .trap rfl) rfl
  | jobImage b=>
    let θ:=sourceLayout R b (loc (.jobImage b)) (loc (.jobImage b)) (loc .serve) (loc .trap) false
    change flow D (θ.code R)
    apply jobFlow D θ R (atIndex (.jobImage b) · rfl) (atEntry (.jobImage b) rfl) (atEntry (.jobImage b) rfl) (atEntry .serve rfl) (atEntry .trap rfl) rfl
  | _=>
    simp [block,replayIngress,phaseClockCode,retirementBankCode,leafPrefix,writeNext,popQueue,pushQueue,
         queuePop,queuePush,bgToJob,jobToBg,swapRegs,virtualWord,choose,neg,jump,inc,dec,clear,NativeFIFO.copy,
         BankInstr.offsetRegs,Instr.offsetRegs,permits]
    all_goals repeat' apply And.intro
    all_goals first | exact wait | exact atEntry _ rfl | apply atIndex _ _ rfl <;> (first | decide +revert | simp [block,phaseClockCode,retirementBankCode])
private theorem stepFrame {w : ℕ} (L : BankProgram) (ω : ℕ→BitVec w) (c : BankConfig w) (cmd : BankInstr)
    (D : ℕ→Prop) (atPC:L[c.cpu.pc]?=some cmd) (old:D c.cpu.pc) (safe:permits D cmd)
    (fall:transfer cmd=false → D (c.cpu.pc+1)) (empty:c.cpu.input=[]) :
    let d:=bankStep L ω c;D d.cpu.pc ∧ d.cpu.input=[] ∧ d.cpu.output=c.cpu.output := by
  cases cmd with
  | core ins=>
    cases ins with
    | bltz i label=>
      change D label at safe
      cases bit:(c.cpu.mem i).msb <;>simp [bankStep,step,atPC,List.getElem?_map,BankInstr.coreOpcode,bit,empty,fall rfl,safe]
    | jmp label=>change D label at safe;simpa [bankStep,step,atPC,List.getElem?_map,BankInstr.coreOpcode,empty] using safe
    | read i=>simp [bankStep,step,atPC,List.getElem?_map,BankInstr.coreOpcode,empty,old]
    | halt=>simp [bankStep,step,atPC,List.getElem?_map,BankInstr.coreOpcode,empty,old]
    | write i=>exact safe.elim
    | _=>simp [bankStep,step,atPC,List.getElem?_map,BankInstr.coreOpcode,Config.assign,empty,fall rfl]
  | _=>simp [bankStep,atPC,Config.assign,empty,fall rfl]
private theorem regionState {w : ℕ} (R : Program) (cap slice : ℕ) (loc : Label→ℕ) (L : BankProgram)
    (linked : ∀ l i,i<(block R cap slice loc l).length → L[loc l+i]?=(block R cap slice loc l)[i]?)
    (ω : ℕ→BitVec w) (c : BankConfig w) (ok:region R cap slice loc c.cpu.pc) (empty:c.cpu.input=[]) :
    let d:=bankStep L ω c;region R cap slice loc d.cpu.pc ∧ d.cpu.input=[] ∧ d.cpu.output=c.cpu.output ∧
      ∀ a,L[c.cpu.pc]?≠some (.core (.write a)) := by
  let D:=region R cap slice loc
  rcases ok with wait|⟨l,active,i,hi,place⟩
  · have rd:L[c.cpu.pc]?=some (.core (.read 16)):=by rw [wait];exact linked .waitInput 0 (by change 0<13;decide)
    have answer:=stepFrame L ω c (.core (.read 16)) D rd (Or.inl wait) (by trivial) (by intro h;cases h) empty
    exact ⟨answer.1,answer.2.1,answer.2.2,fun a bad=>by rw [rd] at bad;cases bad⟩
  · let code:=block R cap slice loc l
    let ins:=code[i]'hi
    have read:code[i]?=some ins:=List.getElem?_eq_getElem hi
    have cmd:L[c.cpu.pc]?=some ins:=place▸(linked l i hi).trans read
    have flowNow:permits D ins:=staticFlow R cap slice loc l active ins (List.mem_of_getElem? read)
    have falls (left:transfer ins=false):D (c.cpu.pc+1):=by
      have next:i+1<code.length:=by
        by_contra bad
        have eq:i=code.length-1:=by change i<code.length at hi;omega
        have lasts:code.getLast?=some ins:=List.getLast?_eq_getElem?.trans (eq▸read)
        have endTrue:=simpleEnds R cap slice loc l active ins lasts;rw [left] at endTrue;contradiction
      rw [place,Nat.add_assoc];exact inside R cap slice loc l (i+1) active next
    have answer:=stepFrame L ω c ins D cmd (Or.inr ⟨l,active,i,hi,place⟩) flowNow falls empty
    refine ⟨answer.1,answer.2.1,answer.2.2,?_⟩
    intro a bad;rw [cmd] at bad;have wrong:ins=.core (.write a):=Option.some.inj bad
    rw [wrong] at flowNow;exact flowNow
private theorem alwaysRegion {w : ℕ} (R : Program) (cap slice : ℕ) (loc : Label→ℕ) (L : BankProgram)
    (linked : ∀ l i,i<(block R cap slice loc l).length → L[loc l+i]?=(block R cap slice loc l)[i]?)
    (ω : ℕ→BitVec w) (c : BankConfig w) (start:region R cap slice loc c.cpu.pc) (empty:c.cpu.input=[]) (t : ℕ) :
    let d:=bankRun L ω c t;d.cpu.input=[] ∧ d.cpu.output=c.cpu.output ∧ ∀ a,L[d.cpu.pc]?≠some (.core (.write a)) := by
  have run (n : ℕ) :region R cap slice loc (bankRun L ω c n).cpu.pc ∧ (bankRun L ω c n).cpu.input=[] ∧ (bankRun L ω c n).cpu.output=c.cpu.output := by
    induction n with
    | zero=>exact ⟨start,empty,rfl⟩
    | succ n ih=>
      rw [show bankRun L ω c (n+1)=bankStep L ω (bankRun L ω c n) from Function.iterate_succ_apply' _ _ _]
      obtain ⟨next,input,out,_⟩:=regionState R cap slice loc L linked ω _ ih.1 ih.2.1
      exact ⟨next,input,out.trans ih.2.2⟩
  obtain ⟨pc,input,out⟩:=run t
  exact ⟨input,out,(regionState R cap slice loc L linked ω _ pc input).2.2.2⟩
private theorem smallDiff {w : ℕ} (a b : ℕ) (ha : a < 2^(w-1)) (hb : b<2^(w-1)) :
    ((BitVec.ofNat w a)-(BitVec.ofNat w b)).msb = decide (a<b) := by
  cases w with
  | zero =>
    have ha' : a=0 := by simpa using ha
    have hb' : b=0 := by simpa using hb
    simp [ha',hb']
  | succ w =>
    have ha' : (BitVec.ofNat (w+1) a).toNat = a := by
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
      simp only [Nat.succ_sub_one] at ha
      rw [pow_succ]; omega
    have hb' : (BitVec.ofNat (w+1) b).toNat=b := by
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
      simp only [Nat.succ_sub_one] at hb
      rw [pow_succ]; omega
    rw [BitVec.msb_eq_decide,decide_eq_decide]
    by_cases h : a<b
    · have h' : BitVec.ofNat (w+1) a < BitVec.ofNat (w+1) b := by change (BitVec.ofNat (w+1) a).toNat < (BitVec.ofNat (w+1) b).toNat; simpa only [ha',hb'] using h
      rw [BitVec.toNat_sub_of_lt h',ha',hb']
      simp only [Nat.succ_sub_one,pow_succ] at *
      omega
    · have h' : BitVec.ofNat (w+1) b ≤ BitVec.ofNat (w+1) a := by
        change (BitVec.ofNat (w+1) b).toNat ≤ (BitVec.ofNat (w+1) a).toNat
        rw [ha',hb']; omega
      rw [BitVec.toNat_sub_of_le h',ha',hb']
      simp only [Nat.succ_sub_one] at *
      omega


private theorem activeExit {w : ℕ} (R : Program) (cap slice : ℕ) (loc : Label→ℕ) (L : BankProgram)
    (linked : ∀ l i,i<(block R cap slice loc l).length → L[loc l+i]?=(block R cap slice loc l)[i]?)
    (ω : ℕ→BitVec w) (c : BankConfig w) (empty:c.cpu.input=[]) (pc:c.cpu.pc=loc .liveDone)
    (boot:c.cpu.mem Reg.booting=0) (one:c.cpu.mem Reg.one=1) (wide:1<2^(w-1)) (t : ℕ) :
    let d:=bankRun L ω c t;d.cpu.input=[] ∧ d.cpu.output=c.cpu.output ∧ ∀ dst,L[d.cpu.pc]?≠some (.core (.write dst)) := by
  have sub:L[loc .liveDone]?=some (.core (.sub Reg.tmp Reg.booting Reg.one)):=linked .liveDone 0 (by change 0<3;decide)
  have jump:L[loc .liveDone+1]?=some (.core (.bltz Reg.tmp (loc .round))):=linked .liveDone 1 (by change 1<3;decide)
  let x:BankConfig w:={c with cpu:=c.cpu.assign Reg.tmp (0-1)}
  let y:BankConfig w:={x with cpu:={x.cpu with pc:=loc .round}}
  have h1:bankStep L ω c=x:=by simp [bankStep,step,pc,sub,List.getElem?_map,BankInstr.coreOpcode,x,one,boot]
  have xp:x.cpu.pc=loc .liveDone+1:=congrArg (·+1) pc
  have sign:((0:BitVec w)-1).msb=true:=by
    change (BitVec.ofNat w 0-BitVec.ofNat w 1).msb=true
    rw [smallDiff _ _ (by omega) wide];decide
  have word:x.cpu.mem Reg.tmp=0-1:=rfl
  have h2:bankStep L ω x=y:=by
    simp only [bankStep,xp,jump,step,List.getElem?_map,Option.map_some,BankInstr.coreOpcode,word,sign,if_true,y]
  cases t with
  | zero=>
    refine ⟨empty,rfl,?_⟩;intro dst h;change L[c.cpu.pc]?=_ at h;rw [pc,sub] at h;cases h
  | succ t=>cases t with
    | zero=>
      change (bankStep L ω c).cpu.input=[] ∧ (bankStep L ω c).cpu.output=c.cpu.output ∧ _
      have eq:bankRun L ω c 1=x:=h1
      refine ⟨h1▸empty,h1▸rfl,?_⟩
      intro dst h;rw [eq,xp,jump] at h;cases h
    | succ r=>
      have combined:bankRun L ω c (r+1+1)=bankRun L ω y r:=by
        change (bankStep L ω)^[r+1+1] c=_
        rw [Function.iterate_succ_apply,Function.iterate_succ_apply,h1,h2];rfl
      have inner:region R cap slice loc y.cpu.pc:=enter R cap slice loc .round rfl
      dsimp only;rw [combined]
      exact alwaysRegion R cap slice loc L linked ω y inner empty r

private theorem stable (linked : LinkedProgramSpec) (R : Program) (cap slice : ℕ) :
    let L:=program R cap slice;let loc:=address R cap slice;
    ∀ (w : ℕ) (ω : ℕ→BitVec w) (c : BankConfig w), c.cpu.input=[] →
      ((c.cpu.pc=loc .liveDone ∧ c.cpu.mem Reg.booting=0 ∧ c.cpu.mem Reg.one=1 ∧ 1<2^(w-1)) ∨
        c.cpu.pc=loc .round ∨ c.cpu.pc=loc .workerImage ∨
        ∃ b : Fin 3,c.cpu.pc=loc (.initImage b) ∨ c.cpu.pc=loc (.jobImage b)) →
      ∀ t,let d:=bankRun L ω c t;d.cpu.input=[] ∧ d.cpu.output=c.cpu.output ∧
        ∀ dst,L[d.cpu.pc]?≠some (.core (.write dst)) := by
  intro L loc w ω c empty start t
  have linkedAt : ∀ l i,i<(block R cap slice loc l).length → L[loc l+i]?=(block R cap slice loc l)[i]? := (linked R cap slice).2
  rcases start with ⟨pc,boot,one,wide⟩|regularEntry
  · exact activeExit R cap slice loc L linkedAt ω c empty pc boot one wide t
  · have inside : region R cap slice loc c.cpu.pc :=by
      rcases regularEntry with pc|pc|⟨b,pc|pc⟩
      · rw [pc];exact enter R cap slice loc .round rfl
      · rw [pc];exact enter R cap slice loc .workerImage rfl
      · rw [pc];exact enter R cap slice loc (.initImage b) rfl
      · rw [pc];exact enter R cap slice loc (.jobImage b) rfl
    exact alwaysRegion R cap slice loc L linkedAt ω c inside empty t

end TailAudit

namespace JobAudit

open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.NativeFIFO

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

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
  | zero=>rfl
  | succ n ih=> rw [runAdd,ih];exact h
private theorem noEarly {w : ℕ} (L : BankProgram) (ω : ℕ→BitVec w) (c : BankConfig w) (n : ℕ)
    (done:¬BankCompleted L (bankRun L ω c n)) : ∀j≤n,¬BankCompleted L (bankRun L ω c j) := by
  intro j hj block
  obtain ⟨v,hv⟩:=Nat.exists_eq_add_of_le hj
  apply done;rw [hv,runAdd,bankFixed L ω _ (blockedStep _ _ _ block)];exact block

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

private structure LinkedJob (R : Program) (L : BankProgram) (θ : JobLayout) : Prop where
  link : ∀ i < (θ.code R).length,L[θ.entry+i]?=(θ.code R)[i]?
  again : θ.advanced=θ.entry
  readAgain : θ.consumed=θ.entry
  base : 22 ≤ θ.base
  entry : ∀ j,L[θ.entry]?≠some (.core (.read j))
  returned : ∀ j,L[θ.blocked]?≠some (.core (.read j))
  trap : L[θ.stuck]?=some (.core (.jmp θ.stuck))

private theorem notBlocked {w : ℕ} (L : BankProgram) (c : BankConfig w) (pc : ℕ) (hp : c.cpu.pc=pc)
    (protect : ∀ j,L[pc]?≠some (.core (.read j))) : ¬BankCompleted L c := by
  rintro ⟨⟨i,cmd⟩,_⟩; rw [hp] at cmd;exact protect _ cmd

private theorem trapped {w : ℕ} (L : BankProgram) (ω : ℕ→BitVec w) (c : BankConfig w) (idx t : ℕ)
    (trap : L[idx]?=some (.core (.jmp idx))) (pc : (bankRun L ω c t).cpu.pc=idx) : ∀ j,¬BankCompleted L (bankRun L ω c j) := by
  let d:=bankRun L ω c t
  have pd:d.cpu.pc=idx:=pc
  have fixing (x : BankConfig w) (h:x.cpu.pc=idx) :bankStep L ω x=x := by
    cases x with
    | mk cpu cells=>
      cases cpu with
      | mk pc mem inp coins out written=>
        change pc=idx at h;subst pc
        simp [bankStep,step,trap,List.getElem?_map,BankInstr.coreOpcode]
  have fixed:bankStep L ω d=d:=fixing d pd
  have nb:¬BankCompleted L d:=notBlocked _ _ idx pc (fun j=>by rw [trap];intro bad;cases bad)
  intro j
  by_cases le:j ≤ t
  · exact noEarly L ω c t nb j le
  · obtain ⟨r,hr⟩:=Nat.exists_eq_add_of_le (by omega : t ≤ j)
    rw [hr,runAdd];change ¬BankCompleted L (bankRun L ω d r);rw [bankFixed _ _ _ fixed];exact nb

private theorem casesOfRun (oneStep : StreamingJobStepSpec) (jobs : StreamingJobRunSpec)
    (R : Program) (L : BankProgram) (θ : JobLayout) (active : LinkedJob R L θ)
    (w : ℕ) (ω η : ℕ→BitVec w) (c : BankConfig w) (s : Config w) (header : List ℕ)
    (wide : 5 < 2^(w-1)) (raw : c.cpu.input.length+1 < 2^(w-1)) (hp:c.cpu.pc=θ.entry)
    (one:c.cpu.mem 4=1) (zero:c.cpu.mem 5=0) (marks:SourcePCMarks c θ.base R.length s.pc)
    (input:JobInput c s header) (bank:∀ a,c.cells (θ.bank,a)=s.mem a)
    (coins:∀ i z,R[(run R η s i).pc]?=some (.coin z) → ω (c.cpu.coinPos+((run R η s i).coinPos-s.coinPos))=η (run R η s i).coinPos) :
      (∀ n, IsCompleted R (run R η s n) → (∀ i < n,¬IsCompleted R (run R η s i)) →
        let v:=run R η s n;
        ∃ t, n ≤ t ∧ t ≤ (n+1)*(R.length+25) ∧ let d:=bankRun L ω c t;
          d.cpu.pc=θ.blocked ∧ d.cpu.input=[] ∧ d.cpu.output=c.cpu.output++(if θ.expose then v.output.drop s.output.length else []) ∧
          d.cpu.coinPos=c.cpu.coinPos+(v.coinPos-s.coinPos) ∧ SourcePCMarks d θ.base R.length v.pc ∧
          (∀ a,d.cells (θ.bank,a)=v.mem a) ∧ (∀ b'≠θ.bank,∀ a,d.cells (b',a)=c.cells (b',a)) ∧
          (∀ (i : ℕ), 2 ≤ i → (i < 16 ∨ 22 ≤ i) → (i < θ.base ∨ θ.base+R.length ≤ i) → d.cpu.mem i=c.cpu.mem i) ∧
          ∀ j ≤ t, ¬BankCompleted L (bankRun L ω c j) ∧ ∃ i ≤ n, ((bankRun L ω c j).cells.support.card:ℕ∞) ≤ (otherBankCells c θ.bank:ℕ∞)+usedCells (run R η s i)+1) ∧
      ((∀ n,¬IsCompleted R (run R η s n)) → ∀ t,¬BankCompleted L (bankRun L ω c t)) := by
  classical
  let simulate:=jobs θ R L active.link active.again active.readAgain w ω η c s header active.base wide raw hp one zero marks input bank
  constructor
  · intro n done early
    have working:=sourceBefore R η s n done early
    obtain ⟨t,lo,hi,pc,tag,⟨h,hh⟩,_,data,frame,regs,out,pos,space⟩:=simulate n true working (fun _=>done) (fun i _ z=>coins i z)
    change (bankRun L ω c t).cpu.pc=θ.blocked at pc
    have words:=hh.2.2.2.2
    rw [done.2] at words
    have inputEnd: (bankRun L ω c t).cpu.input=[] := (List.append_eq_nil_iff.mp words.symm).2
    exact ⟨t,lo,hi,pc,inputEnd,out,pos,tag,data,frame,regs,fun j hj=>⟨noEarly _ _ _ _ (notBlocked _ _ _ pc active.returned) j hj,space j hj⟩⟩
  · intro diverges
    by_cases stopped : ∃ n,¬jobRunning R (run R η s n)
    · let n:=Nat.find stopped
      let v:=run R η s n
      have fail : ¬jobRunning R v:=Nat.find_spec stopped
      have inOrder : ∀ i < n,jobRunning R (run R η s i) :=fun i hi=>not_not.mp (Nat.find_min stopped hi)
      have reason:=failed R v fail (diverges n)
      obtain ⟨t,_,_,hp',marks',⟨h,ih⟩,raw',bank',_,regs,_,_,_⟩:=simulate n false inOrder (by simp) (fun i _ z=>coins i z)
      let d:=bankRun L ω c t
      change d.cpu.pc=θ.entry at hp'
      have keep (i:ℕ) (low:2 ≤ i) (small:i < 16) : d.cpu.mem i=c.cpu.mem i:=regs i low (Or.inl small) (Or.inl (lt_of_lt_of_le (by omega) active.base))
      have inside:d.cpu.input.length+1 < 2^(w-1):=by change (bankRun L ω c t).cpu.input.length + 1 < _;omega
      have cannotCoin:∀ z,R[v.pc]?=some (.coin z) → ω d.cpu.coinPos=η v.coinPos := by
        intro z h;rcases reason with h'|h' <;> rw [h'] at h <;> cases h
      obtain ⟨u,_,_,pc',_⟩:=(oneStep θ R).2 L active.link w ω η d v h active.base wide inside hp' ((keep 4 (by decide) (by decide)).trans one) ((keep 5 (by decide) (by decide)).trans zero) marks' ih bank' cannotCoin
      have trapExit:θ.exit v.input (VirtualStep.decode R[v.pc]?)=θ.stuck := by
        rcases reason with h'|h' <;> simp [h',VirtualStep.decode,JobLayout.exit]
      apply trapped L ω c θ.stuck (t+u) active.trap
      rw [runAdd];exact pc'.trans trapExit
    · intro t
      have inOrder : ∀ i < t,jobRunning R (run R η s i):=fun i _=>not_not.mp (fun h=>stopped ⟨i,h⟩)
      obtain ⟨u,lo,_,pc,_⟩:=simulate t false inOrder (by simp) (fun i _ z=>coins i z)
      change (bankRun L ω c u).cpu.pc=θ.entry at pc
      exact noEarly _ _ _ _ (notBlocked _ _ _ pc active.entry) _ lo
private theorem compiled (R : Program) (cap slice : ℕ) (b : Fin 3) (live : Bool) (L : BankProgram) (loc : Label→ℕ)
    (atLabel : ∀ l i,i < (block R cap slice loc l).length → L[loc l+i]?=(block R cap slice loc l)[i]?) :
    let label:=if live then Label.liveImage b else .jobImage b;let ret:=if live then Label.liveDone else .serve;
    LinkedJob R L (sourceLayout R b (loc label) (loc label) (loc ret) (loc .trap) live) := by
  let label:=if live then Label.liveImage b else .jobImage b
  let ret:=if live then Label.liveDone else .serve
  let θ:=sourceLayout R b (loc label) (loc label) (loc ret) (loc .trap) live
  change LinkedJob R L θ
  have actual:block R cap slice loc label=θ.code R:=by cases live <;> rfl
  have entry0:(θ.code R)[0]?=some (.core (.sub 19 21 4)) := by rfl
  have startL:L[θ.entry]?=some (.core (.sub 19 21 4)):=by
    have h:=atLabel label 0 (by rw [actual];exact List.length_pos_of_ne_nil (List.ne_nil_of_mem (List.mem_of_getElem? entry0)))
    change L[loc label+0]?=_ at h
    rw [Nat.add_zero,actual,entry0] at h;exact h
  have linkedImage : ∀ i < (θ.code R).length, L[θ.entry+i]?=(θ.code R)[i]? := by
    intro i hi;have h:=atLabel label i (by rwa [actual]);change L[loc label+i]?=_ at h;rw [actual] at h;exact h
  have trap : L[loc .trap]?=some (.core (.jmp (loc .trap))):=atLabel .trap 0 (by change 0 < 1;decide)
  refine ⟨linkedImage,rfl,rfl,?_,?_,?_,trap⟩
  · change 22 ≤ 128+b.val*R.length;omega
  · intro j;rw [startL];intro h;cases h
  · intro j
    cases live with
    | true=>
      have h:L[loc .liveDone]?=some (.core (.sub Reg.tmp Reg.booting Reg.one)):=atLabel .liveDone 0 (by change 0 < 3;decide)
      change L[loc .liveDone]?≠_;rw [h];intro bad;cases bad
    | false=>
      have h:L[loc .serve]?=some (.core (.sub Reg.tmp Reg.service Reg.one)):=atLabel .serve 0 (by change 0 < 7;decide)
      change L[loc .serve]?≠_;rw [h];intro bad;cases bad

private theorem jobs (linked : LinkedProgramSpec) (oneStep : StreamingJobStepSpec)
    (jobs : StreamingJobRunSpec) (R : Program) (cap slice : ℕ) (b : Fin 3) (live : Bool) :
    let L:=program R cap slice;let loc:=address R cap slice;
    let entry:=loc (if live then .liveImage b else .jobImage b);let done:=loc (if live then .liveDone else .serve);
    ∀ (w : ℕ) (ω η : ℕ→BitVec w) (c : BankConfig w) (s : Config w) (header : List ℕ),
      5 < 2^(w-1) → c.cpu.input.length+1 < 2^(w-1) → c.cpu.pc=entry → c.cpu.mem Reg.one=1 → c.cpu.mem Reg.zero=0 →
      SourcePCMarks c (sourceMarks R b) R.length s.pc → JobInput c s header → (∀ a,c.cells (b.val,a)=s.mem a) →
      (∀ i z,R[(run R η s i).pc]?=some (.coin z) → ω (c.cpu.coinPos+((run R η s i).coinPos-s.coinPos))=η (run R η s i).coinPos) →
      (∀ n, IsCompleted R (run R η s n) → (∀ i < n,¬IsCompleted R (run R η s i)) →
        let v:=run R η s n;
        ∃ t, n ≤ t ∧ t ≤ (n+1)*(R.length+25) ∧ let d:=bankRun L ω c t;
          d.cpu.pc=done ∧ d.cpu.input=[] ∧ d.cpu.output=c.cpu.output++(if live then v.output.drop s.output.length else []) ∧
          d.cpu.coinPos=c.cpu.coinPos+(v.coinPos-s.coinPos) ∧ SourcePCMarks d (sourceMarks R b) R.length v.pc ∧
          (∀ a,d.cells (b.val,a)=v.mem a) ∧ (∀ b'≠b.val,∀ a,d.cells (b',a)=c.cells (b',a)) ∧
          (∀ (i : ℕ), 2 ≤ i → (i < 16 ∨ 22 ≤ i) → (i < sourceMarks R b ∨ sourceMarks R b+R.length ≤ i) → d.cpu.mem i=c.cpu.mem i) ∧
          ∀ j ≤ t, ¬BankCompleted L (bankRun L ω c j) ∧ ∃ i ≤ n, ((bankRun L ω c j).cells.support.card:ℕ∞) ≤ (otherBankCells c b.val:ℕ∞)+usedCells (run R η s i)+1) ∧
      ((∀ n,¬IsCompleted R (run R η s n)) → ∀ t,¬BankCompleted L (bankRun L ω c t)) := by
  dsimp only
  intro w ω η c s header hw raw hp h1 h0 marks inmap data coins
  exact casesOfRun oneStep jobs R _ _ (compiled R cap slice b live _ _ (linked R cap slice).2) w ω η c s header hw raw hp h1 h0 marks inmap data coins

end JobAudit

private def put {w : ℕ} (c : BankConfig w) (loc i : ℕ) (v : BitVec w) : BankConfig w :=
  {c with cpu:={c.cpu.assign i v with pc:=loc}}

private def go {w : ℕ} (c : BankConfig w) (loc : ℕ) : BankConfig w :=
  {c with cpu:={c.cpu with pc:=loc}}

@[simp] private theorem readPut {w : ℕ} (c : BankConfig w) (loc i : ℕ) (v : BitVec w) (a : ℕ) :
    (put c loc i v).cpu.mem a = if a=i then v else c.cpu.mem a := by
  by_cases h : a=i <;> simp [h,put,Config.assign,Function.update]

@[simp] private theorem readGo {w : ℕ} (c : BankConfig w) (loc a : ℕ) :
    (go c loc).cpu.mem a = c.cpu.mem a := rfl

private theorem next {w t : ℕ} {L : BankProgram} {ω : ℕ → BitVec w} {c x y : BankConfig w}
    (h : bankRun L ω c t=x) (g : bankStep L ω x=y) : bankRun L ω c (t+1)=y := by
  change (bankStep L ω)^[t+1] c=_
  rw [Function.iterate_succ_apply']
  change bankStep L ω (bankRun L ω c t)=y
  rw [h]; exact g

private theorem addAt {w i j k ep : ℕ} {L : BankProgram} {ω : ℕ → BitVec w} {c : BankConfig w}
    (hp : c.cpu.pc=ep) (h : L[ep]?=some (.core (.add i j k))) (v : BitVec w) (hv : c.cpu.mem j+c.cpu.mem k=v) :
    bankStep L ω c = put c (ep+1) i v := by
  simp [bankStep,step,hp,h,List.getElem?_map,BankInstr.coreOpcode,put,Config.assign,hv]

private theorem subAt {w i j k ep : ℕ} {L : BankProgram} {ω : ℕ → BitVec w} {c : BankConfig w}
    (hp : c.cpu.pc=ep) (h : L[ep]?=some (.core (.sub i j k))) (v : BitVec w) (hv : c.cpu.mem j-c.cpu.mem k=v) :
    bankStep L ω c = put c (ep+1) i v := by
  simp [bankStep,step,hp,h,List.getElem?_map,BankInstr.coreOpcode,put,Config.assign,hv]


private theorem branchAt {w i ep label : ℕ} {L : BankProgram} {ω : ℕ → BitVec w} {c : BankConfig w}
    (hp : c.cpu.pc=ep) (h : L[ep]?=some (.core (.bltz i label))) (v : Bool)
    (hv : (c.cpu.mem i).msb=v) : bankStep L ω c = go c (if v then label else ep+1) := by
  cases v <;> simp [bankStep,step,hp,h,List.getElem?_map,BankInstr.coreOpcode,go,hv]

private theorem jumpAt {w ep label : ℕ} {L : BankProgram} {ω : ℕ → BitVec w} {c : BankConfig w}
    (hp : c.cpu.pc=ep) (h : L[ep]?=some (.core (.jmp label))) : bankStep L ω c = go c label := by
  simp [bankStep,step,hp,h,List.getElem?_map,BankInstr.coreOpcode,go]

private theorem smallDiff {w : ℕ} (a b : ℕ) (ha : a < 2^(w-1)) (hb : b<2^(w-1)) :
    ((BitVec.ofNat w a)-(BitVec.ofNat w b)).msb = decide (a<b) := by
  cases w with
  | zero =>
    have ha' : a=0 := by simpa using ha
    have hb' : b=0 := by simpa using hb
    simp [ha',hb']
  | succ w =>
    have ha' : (BitVec.ofNat (w+1) a).toNat = a := by
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
      simp only [Nat.succ_sub_one] at ha
      rw [pow_succ]; omega
    have hb' : (BitVec.ofNat (w+1) b).toNat=b := by
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
      simp only [Nat.succ_sub_one] at hb
      rw [pow_succ]; omega
    rw [BitVec.msb_eq_decide,decide_eq_decide]
    by_cases h : a<b
    · have h' : BitVec.ofNat (w+1) a < BitVec.ofNat (w+1) b := by change (BitVec.ofNat (w+1) a).toNat < (BitVec.ofNat (w+1) b).toNat; simpa only [ha',hb'] using h
      rw [BitVec.toNat_sub_of_lt h',ha',hb']
      simp only [Nat.succ_sub_one,pow_succ] at *
      omega
    · have h' : BitVec.ofNat (w+1) b ≤ BitVec.ofNat (w+1) a := by
        change (BitVec.ofNat (w+1) b).toNat ≤ (BitVec.ofNat (w+1) a).toNat
        rw [ha',hb']; omega
      rw [BitVec.toNat_sub_of_le h',ha',hb']
      simp only [Nat.succ_sub_one] at *
      omega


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
  | zero=>rfl
  | succ n ih=> rw [runAdd,ih];exact h
private theorem noEarly {w : ℕ} (L : BankProgram) (ω : ℕ→BitVec w) (c : BankConfig w) (n : ℕ)
    (done:¬BankCompleted L (bankRun L ω c n)) : ∀j≤n,¬BankCompleted L (bankRun L ω c j) := by
  intro j hj block
  obtain ⟨v,hv⟩:=Nat.exists_eq_add_of_le hj
  apply done;rw [hv,runAdd,bankFixed L ω _ (blockedStep _ _ _ block)];exact block

private theorem firstComplete {w : ℕ} (L : BankProgram) (ω : ℕ→BitVec w) (c d : BankConfig w) :
    bankComplete L ω c=some d ↔ ∃ n, d=bankRun L ω c n ∧ BankCompleted L d ∧ ∀ i<n,¬BankCompleted L (bankRun L ω c i) := by
  classical
  by_cases existsN:∃n,BankCompleted L (bankRun L ω c n)
  · rw [bankComplete,dif_pos existsN,Option.some.injEq]
    constructor
    · intro hd;subst d;exact ⟨_,rfl,Nat.find_spec existsN,fun _ h=>Nat.find_min existsN h⟩
    · rintro ⟨n,hd,done,no⟩
      have hn:Nat.find existsN=n:=by
        have a:=Nat.find_min' existsN (hd▸done)
        have b:¬Nat.find existsN<n:=fun h=>no _ h (Nat.find_spec existsN)
        omega
      rw [hn,hd]
  · rw [bankComplete,dif_neg existsN]
    constructor
    · intro h;cases h
    · rintro ⟨n,h,done,_⟩;exact (existsN ⟨n,h▸done⟩).elim

private theorem selectLive {w : ℕ} (L : BankProgram) (loc : Label→ℕ) (b : Fin 3)
    (linked : ∀ i<5,L[loc .runLive+i]?=(choose Reg.live loc Label.liveImage)[i]?)
    (ω : ℕ→BitVec w) (c : BankConfig w) (pc:c.cpu.pc=loc .runLive) (role:c.cpu.mem Reg.live=BitVec.ofNat w b.val)
    (one:c.cpu.mem Reg.one=1) (wide:6<2^(w-1)) :
    ∃ t,2 ≤ t ∧ t ≤ 5 ∧ let d:=bankRun L ω c t;d.cpu.pc=loc (.liveImage b) ∧ d.cpu.input=c.cpu.input ∧
      d.cpu.output=c.cpu.output ∧ d.cpu.coinPos=c.cpu.coinPos ∧ d.cells=c.cells ∧
      ∀ i,i≠Reg.tmp → d.cpu.mem i=c.cpu.mem i := by
  have p0:L[loc .runLive]?=some (.core (.sub Reg.tmp Reg.live Reg.one)):=linked 0 (by decide)
  have p1:L[loc .runLive+1]?=some (.core (.bltz Reg.tmp (loc (.liveImage 0)))):=linked 1 (by decide)
  have p2:L[loc .runLive+2]?=some (.core (.sub Reg.tmp Reg.tmp Reg.one)):=linked 2 (by decide)
  have p3:L[loc .runLive+3]?=some (.core (.bltz Reg.tmp (loc (.liveImage 1)))):=linked 3 (by decide)
  have p4:L[loc .runLive+4]?=some (.core (.jmp (loc (.liveImage 2)))):=linked 4 (by decide)
  have sign0:((0:BitVec w)-1).msb=true:=by change (BitVec.ofNat w 0-BitVec.ofNat w 1).msb=true;rw [smallDiff _ _ (by omega) (by omega)];decide
  have sign1:((1:BitVec w)-1).msb=false:=by simp
  have sign2:((BitVec.ofNat w 2)-1).msb=false:=by change (BitVec.ofNat w 2-BitVec.ofNat w 1).msb=false;rw [smallDiff _ _ (by omega) (by omega)];decide
  have minus2:BitVec.ofNat w 2-1=1:=by change BitVec.ofNat w (1+1)-1=1;rw [BitVec.ofNat_add];simp
  fin_cases b
  · change c.cpu.mem Reg.live=BitVec.ofNat w 0 at role
    let x1:=put c (loc .runLive+1) Reg.tmp (BitVec.ofNat w 0-1)
    have h1:bankRun L ω c 1=x1:=next (show bankRun L ω c 0=c by rfl) (subAt pc p0 _ (by rw [role,one]))
    have w1:x1.cpu.mem Reg.tmp=BitVec.ofNat w 0-1:=rfl
    let x2:=go x1 (loc (.liveImage 0))
    have h2:bankRun L ω c 2=x2:=next h1 (branchAt (ep:=loc .runLive+1) rfl p1 true (by rw [w1];exact sign0))
    refine ⟨2,by decide,by decide,?_⟩
    dsimp only;rw [h2];refine ⟨rfl,rfl,rfl,rfl,rfl,?_⟩
    intro i hi;simp [x2,x1,hi]
  · change c.cpu.mem Reg.live=BitVec.ofNat w 1 at role
    let x1:=put c (loc .runLive+1) Reg.tmp (BitVec.ofNat w 1-1)
    have h1:bankRun L ω c 1=x1:=next (show bankRun L ω c 0=c by rfl) (subAt pc p0 _ (by rw [role,one]))
    have w1:x1.cpu.mem Reg.tmp=BitVec.ofNat w 1-1:=rfl
    let x2:=go x1 (loc .runLive+2)
    have h2:bankRun L ω c 2=x2:=next h1 (branchAt (ep:=loc .runLive+1) rfl p1 false (by rw [w1];exact sign1))
    let x3:=put x2 (loc .runLive+3) Reg.tmp ((0:BitVec w)-1)
    have hv:x2.cpu.mem Reg.tmp-x2.cpu.mem Reg.one=(0:BitVec w)-1:=by change (BitVec.ofNat w 1-1)-c.cpu.mem Reg.one=_;rw [one];simp
    have h3:bankRun L ω c 3=x3:=next h2 (subAt (ep:=loc .runLive+2) rfl p2 _ hv)
    have w3:x3.cpu.mem Reg.tmp=(0:BitVec w)-1:=rfl
    let x4:=go x3 (loc (.liveImage 1))
    have h4:bankRun L ω c 4=x4:=next h3 (branchAt (ep:=loc .runLive+3) rfl p3 true (by rw [w3];exact sign0))
    refine ⟨4,by decide,by decide,?_⟩
    dsimp only;rw [h4];refine ⟨rfl,rfl,rfl,rfl,rfl,?_⟩
    intro i hi;simp [x4,x3,x2,x1,hi]
  · change c.cpu.mem Reg.live=BitVec.ofNat w 2 at role
    let x1:=put c (loc .runLive+1) Reg.tmp (BitVec.ofNat w 2-1)
    have h1:bankRun L ω c 1=x1:=next (show bankRun L ω c 0=c by rfl) (subAt pc p0 _ (by rw [role,one]))
    have w1:x1.cpu.mem Reg.tmp=BitVec.ofNat w 2-1:=rfl
    let x2:=go x1 (loc .runLive+2)
    have h2:bankRun L ω c 2=x2:=next h1 (branchAt (ep:=loc .runLive+1) rfl p1 false (by rw [w1];exact sign2))
    let x3:=put x2 (loc .runLive+3) Reg.tmp ((1:BitVec w)-1)
    have hv:x2.cpu.mem Reg.tmp-x2.cpu.mem Reg.one=(1:BitVec w)-1:=by change (BitVec.ofNat w 2-1)-c.cpu.mem Reg.one=_;rw [one];rw [minus2]
    have h3:bankRun L ω c 3=x3:=next h2 (subAt (ep:=loc .runLive+2) rfl p2 _ hv)
    have w3:x3.cpu.mem Reg.tmp=(1:BitVec w)-1:=rfl
    let x4:=go x3 (loc .runLive+4)
    have h4:bankRun L ω c 4=x4:=next h3 (branchAt (ep:=loc .runLive+3) rfl p3 false (by rw [w3];exact sign1))
    let x5:=go x4 (loc (.liveImage 2))
    have h5:bankRun L ω c 5=x5:=next h4 (jumpAt (ep:=loc .runLive+4) rfl p4)
    refine ⟨5,by decide,by decide,?_⟩
    dsimp only;rw [h5];refine ⟨rfl,rfl,rfl,rfl,rfl,?_⟩
    intro i hi;simp [x5,x4,x3,x2,x1,hi]
private theorem queryHeader {w : ℕ} (L :BankProgram) (loc:Label→ℕ)
    (linked:∀ i<3,L[loc .query+i]?=(block [] 0 0 loc .query)[i]?)
    (ω : ℕ→BitVec w) (c : BankConfig w) (κ : QKind) (pat : List ℕ)
    (parsed:IngressParsed c (.qry κ pat) (loc .edit) (loc .query)) (zero:c.cpu.mem Reg.zero=0) (two:c.cpu.mem Reg.two=BitVec.ofNat w 2) :
    let d:=bankRun L ω c 3;d.cpu.pc=loc .runLive ∧ d.cpu.input=c.cpu.input ∧ d.cpu.output=c.cpu.output ∧
      d.cpu.coinPos=c.cpu.coinPos ∧ d.cells=c.cells ∧ (∀ i,i≠Reg.rawLeft → i≠Reg.headerLeft → d.cpu.mem i=c.cpu.mem i) ∧
      ∀ s : Config w,s.input=(.qry κ pat : Op).words → JobInput d s [2+κ.code,pat.length] := by
  obtain ⟨pc,input,tag,count⟩:=parsed
  have p0:L[loc .query]?=some (.core (.add Reg.rawLeft Reg.position Reg.zero)):=linked 0 (by decide)
  have p1:L[loc .query+1]?=some (.core (.add Reg.headerLeft Reg.two Reg.zero)):=linked 1 (by decide)
  have p2:L[loc .query+2]?=some (.core (.jmp (loc .runLive))):=linked 2 (by decide)
  let x:=put c (loc .query+1) Reg.rawLeft (BitVec.ofNat w pat.length)
  let y:=put x (loc .query+2) Reg.headerLeft (BitVec.ofNat w 2)
  let z:=go y (loc .runLive)
  have h1:bankRun L ω c 1=x:=next (show bankRun L ω c 0=c by rfl) (addAt pc p0 _ (by change c.cpu.mem 17+c.cpu.mem 5=_;rw [count,zero];simp))
  have h2:bankRun L ω c 2=y:=next h1 (addAt (ep:=loc .query+1) rfl p1 _ (by change c.cpu.mem Reg.two+c.cpu.mem Reg.zero=_;rw [two,zero];simp))
  have h3:bankRun L ω c 3=z:=next h2 (jumpAt (ep:=loc .query+2) rfl p2)
  dsimp only;rw [h3];refine ⟨rfl,rfl,rfl,rfl,rfl,?_,?_⟩
  · intro i hi hj;simp [z,y,x,hi,hj]
  · intro s hs;refine ⟨by change 2 ≤ 3;decide,rfl,?_,?_,?_⟩
    · change BitVec.ofNat w pat.length=BitVec.ofNat w c.cpu.input.length;rw [input]
    · intro i hi;change i<2 at hi;interval_cases i
      · exact tag
      · exact count
    · change s.input=[2+κ.code,pat.length]++c.cpu.input;rw [hs,input];rfl
private theorem inputFrame {w : ℕ} (a b : BankConfig w) (s : Config w) (h : List ℕ)
    (inp:b.cpu.input=a.cpu.input) (file:∀ i<22,b.cpu.mem i=a.cpu.mem i) (ok:JobInput a s h):JobInput b s h:=by
  obtain ⟨bound,count,raw,data,words⟩:=ok
  refine ⟨bound,(file _ (by decide)).trans count,?_,?_,?_⟩
  · rw [inp,file _ (by decide)];exact raw
  · intro j hj;rw [file _ (by omega)];exact data j hj
  · rw [inp];exact words
private theorem prepareQuery (ingress : ReplayIngressSpec) (R : Program) (cap slice : ℕ) (loc : Label→ℕ) (L : BankProgram)
    (linked : ∀ l i,i<(block R cap slice loc l).length → L[loc l+i]?=(block R cap slice loc l)[i]?)
    {w : ℕ} (ω : ℕ→BitVec w) (c : BankConfig w) (s : Config w) (b : Fin 3) (κ : QKind) (pat : List ℕ)
    (wide : 6<2^(w-1)) (pc:c.cpu.pc=loc .waitInput) (input:c.cpu.input=(.qry κ pat : Op).words)
    (virtual:s.input=(.qry κ pat : Op).words) (role:c.cpu.mem Reg.live=BitVec.ofNat w b.val) (one:c.cpu.mem Reg.one=1)
    (zero:c.cpu.mem Reg.zero=0) (two:c.cpu.mem Reg.two=BitVec.ofNat w 2) :
    ∃ t,t ≤ 17 ∧ let d:=bankRun L ω c t;d.cpu.pc=loc (.liveImage b) ∧ d.cpu.input=pat ∧ d.cpu.output=c.cpu.output ∧
      d.cpu.coinPos=c.cpu.coinPos ∧ d.cells=c.cells ∧ (∀ (i : ℕ), i=4 ∨ i=5 ∨ 25 ≤ i → d.cpu.mem i=c.cpu.mem i) ∧
      JobInput d s [2+κ.code,pat.length] := by
  obtain ⟨a,ma,parsed,_,fr1,io1,_⟩:=ingress.1 L (loc .waitInput) (loc .edit) (loc .query) (linked .waitInput)
    w ω c (c.cpu.mem 3).toNat (.qry κ pat) pc input (by simp) one zero wide (by intro i h;cases h)
  let x:=bankRun L ω c a
  have keep1 (i : ℕ) (ok:i=4 ∨ i=5 ∨ 25 ≤ i) :x.cpu.mem i=c.cpu.mem i:=fr1 i (by omega) (by omega)
  obtain ⟨cells1,out1,coin1⟩:=io1 a le_rfl
  have zero1:x.cpu.mem Reg.zero=0:=(keep1 5 (by omega)).trans zero
  have two1:x.cpu.mem Reg.two=BitVec.ofNat w 2:=(keep1 84 (by omega)).trans two
  obtain ⟨run2,inp2,out2,coin2,cells2,fr2,head⟩:=queryHeader L loc (linked .query) ω x κ pat parsed zero1 two1
  let y:=bankRun L ω x 3
  have keep2 (i : ℕ) (ok:i=4 ∨ i=5 ∨ 25 ≤ i) :y.cpu.mem i=c.cpu.mem i:=
    (fr2 i (by change i≠20;omega) (by change i≠21;omega)).trans (keep1 i ok)
  obtain ⟨u,_,mu,pc3,inp3,out3,coin3,cells3,fr3⟩:=selectLive L loc b (linked .runLive) ω y run2
    ((keep2 41 (by omega)).trans role) ((keep2 4 (by omega)).trans one) wide
  let z:=bankRun L ω y u
  have joined:bankRun L ω c (a+3+u)=z:=by rw [runAdd L ω c (a+3),runAdd L ω c a]
  refine ⟨a+3+u,by omega,?_⟩;dsimp only;rw [joined]
  refine ⟨pc3,inp3.trans (inp2.trans parsed.2.1),out3.trans (out2.trans out1),coin3.trans (coin2.trans coin1),
    cells3.trans (cells2.trans cells1),?_,?_⟩
  · intro i ok;exact (fr3 i (by change i≠24;omega)).trans (keep2 i ok)
  · exact inputFrame y z s _ inp3 (fun i hi=>fr3 _ (by change i≠24;omega)) (head s virtual)
private theorem bankAfter {w : ℕ} (L : BankProgram) (ω : ℕ→BitVec w) (c : BankConfig w) (t : ℕ) (x d : BankConfig w)
    (reached:bankRun L ω c t=x) (alive:¬BankCompleted L x) (done:bankComplete L ω c=some d) :
    ∃ r, bankRun L ω x r=d ∧ BankCompleted L d := by
  obtain ⟨n,nd,closed,_⟩:=(firstComplete L ω c d).1 done
  have nt:¬n≤t:=fun he=>(noEarly L ω c t (reached▸alive) n he) (nd▸closed)
  obtain ⟨r,rr⟩:=Nat.exists_eq_add_of_le (by omega : t≤n)
  rw [rr,runAdd,reached] at nd;exact ⟨r,nd.symm,closed⟩
private theorem imageOpen (R : Program) (cap slice : ℕ) (b : Fin 3) (loc : Label→ℕ) (L : BankProgram)
    (linked:∀ i,i<(block R cap slice loc (.liveImage b)).length → L[loc (.liveImage b)+i]?=(block R cap slice loc (.liveImage b))[i]?) :
    ∀ j,L[loc (.liveImage b)]?≠some (.core (.read j)) := by
  let θ:=sourceLayout R b (loc (.liveImage b)) (loc (.liveImage b)) (loc .liveDone) (loc .trap) true
  have head:(θ.code R)[0]?=some (.core (.sub 19 21 4)):=rfl
  have p:=linked 0 (List.getElem?_eq_some_iff.mp head).choose
  change L[loc (.liveImage b)+0]?=(θ.code R)[0]? at p;rw [Nat.add_zero,head] at p
  intro j bad;rw [p] at bad;cases bad

theorem solution (linked : LinkedProgramSpec) (ingress : ReplayIngressSpec)
    (oneStep : StreamingJobStepSpec) (jobs : StreamingJobRunSpec) (R : Program) (cap slice : ℕ) (b : Fin 3) :
    let L:=program R cap slice;let loc:=address R cap slice;
    ∀ (w : ℕ) (ω η : ℕ→BitVec w) (c : BankConfig w) (s : Config w) (κ : QKind) (pat : List ℕ),
      6 < 2^(w-1) → pat.length+1 < 2^(w-1) → c.cpu.pc=loc .waitInput →
      c.cpu.input=(.qry κ pat : Op).words → s.input=(.qry κ pat : Op).words → c.cpu.mem Reg.live=BitVec.ofNat w b.val →
      c.cpu.mem Reg.booting=0 → c.cpu.mem Reg.one=1 → c.cpu.mem Reg.zero=0 → c.cpu.mem Reg.two=BitVec.ofNat w 2 →
      SourcePCMarks c (sourceMarks R b) R.length s.pc → (∀ a,c.cells (b.val,a)=s.mem a) →
      (∀ i z,R[(run R η s i).pc]?=some (.coin z) → ω (c.cpu.coinPos+((run R η s i).coinPos-s.coinPos))=η (run R η s i).coinPos) →
      ∀ done,bankComplete L ω c=some done → ∃ v,complete R η s=some v ∧
        done.cpu.output=c.cpu.output++v.output.drop s.output.length ∧
        ∃ readTicks sourceTicks finishTicks,readTicks ≤ 17 ∧ sourceTicks ≤ (finishTicks+1)*(R.length+25) ∧
          v=run R η s finishTicks ∧ IsCompleted R v ∧
          (∀ i<finishTicks,¬IsCompleted R (run R η s i)) ∧
          (bankRun L ω c readTicks).cpu.pc=loc (.liveImage b) ∧
          (bankRun L ω c (readTicks+sourceTicks)).cpu.pc=loc .liveDone ∧
          ∀ j,(bankRun L ω c (readTicks+sourceTicks+j)).cpu.output=done.cpu.output := by
  classical
  intro L loc w ω η c s κ pat wide fits pc input virtual role boot one zero two marks cells coins d hd
  have atLabel : ∀ l i,i<(block R cap slice loc l).length → L[loc l+i]?=(block R cap slice loc l)[i]? := (linked R cap slice).2
  obtain ⟨a,ma,entry,raw,out,cursor,bank,frame,header⟩:=prepareQuery ingress R cap slice loc L atLabel ω c s b κ pat wide pc input virtual role one zero two
  let x:=bankRun L ω c a
  have first:x.cpu.pc=loc (.liveImage b):=entry
  have pos:x.cpu.coinPos=c.cpu.coinPos:=cursor
  have oneX:x.cpu.mem Reg.one=1:=(frame 4 (by omega)).trans one
  have zeroX:x.cpu.mem Reg.zero=0:=(frame 5 (by omega)).trans zero
  have bootX:x.cpu.mem Reg.booting=0:=(frame 81 (by omega)).trans boot
  have base:128 ≤ sourceMarks R b:=by simp [sourceMarks]
  have mx:SourcePCMarks x (sourceMarks R b) R.length s.pc:=fun i hi=>(frame _ (by omega)).trans (marks i hi)
  have bx:∀ i,x.cells (b.val,i)=s.mem i:=by intro i;change (bankRun L ω c a).cells (b.val,i)=_;rw [bank];exact cells i
  have matchCoins (i z : ℕ) (h:R[(run R η s i).pc]?=some (.coin z)) :
      ω (x.cpu.coinPos+((run R η s i).coinPos-s.coinPos))=η (run R η s i).coinPos:=by rw [pos];exact coins i z h
  have fitX:x.cpu.input.length+1 < 2^(w-1):=by change (bankRun L ω c a).cpu.input.length+1<_;rw [raw];exact fits
  have notBlocked:¬BankCompleted L x:=by
    rintro ⟨⟨j,h⟩,_⟩;rw [first] at h;exact imageOpen R cap slice b loc L (atLabel (.liveImage b)) j h
  obtain ⟨later,laterEnd,closed⟩:=bankAfter L ω c a x d rfl notBlocked hd
  have behave:=JobAudit.jobs linked oneStep jobs R cap slice b true w ω η x s [2+κ.code,pat.length] (by omega) fitX first oneX zeroX mx header bx matchCoins
  have finite:∃n,IsCompleted R (run R η s n):=by
    by_contra fail
    have nope:=behave.2 (fun n h=>fail ⟨n,h⟩) later
    rw [laterEnd] at nope;exact nope closed
  let n:=Nat.find finite
  let v:=run R η s n
  have done:IsCompleted R v:=Nat.find_spec finite
  have minimal:∀ i<n,¬IsCompleted R (run R η s i):=fun _ h=>Nat.find_min finite h
  obtain ⟨u,_,upper,returned,empty,wrote,_,_,_,_,regs,never⟩:=behave.1 n done minimal
  let y:=bankRun L ω x u
  have ret:y.cpu.pc=loc .liveDone:=returned
  have hOne:y.cpu.mem Reg.one=1:=(regs 4 (by decide) (by decide) (Or.inl (by omega))).trans oneX
  have hBoot:y.cpu.mem Reg.booting=0:=(regs 81 (by decide) (by decide) (Or.inl (by omega))).trans bootX
  have silent := TailAudit.stable linked R cap slice w ω y empty (Or.inl ⟨ret,hBoot,hOne,by omega⟩)
  have uBefore:¬later ≤ u:=fun h=>(never later h).1 (laterEnd▸closed)
  obtain ⟨extra,hElapsed⟩:=Nat.exists_eq_add_of_le (by omega : u≤later)
  have finish:bankRun L ω y extra=d:=by rw [hElapsed,runAdd] at laterEnd;exact laterEnd
  have finalOut:d.cpu.output=y.cpu.output:=by rw [←finish];exact (silent extra).2.1
  have effect:y.cpu.output=c.cpu.output++v.output.drop s.output.length:=by
    change y.cpu.output=x.cpu.output++v.output.drop s.output.length at wrote
    rw [wrote];change (bankRun L ω c a).cpu.output++_= _;rw [out]
  have combined:bankRun L ω c (a+u)=y:=runAdd L ω c a u
  refine ⟨v,dif_pos finite,finalOut.trans effect,a,u,n,ma,upper,rfl,done,minimal,first,?_,?_⟩
  · rw [combined];exact ret
  · intro j;rw [runAdd L ω c (a+u) j,combined,finalOut];exact (silent j).2.1
