-- Prove2me | solution 1 for DynApproxIdx.Main.native_fifo_phase_launch
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T19:34:11.789417+00:00
-- url     : https://prove2.me/submissions/12ce2111-540a-4bd7-95b1-8e0cc2500229

import Definitions.hex_41.hex_08.Def_DynApproxIdx_Main_PhaseLaunchImage

open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.NativeFIFO

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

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
    ((BitVec.ofNat w a)-(BitVec.ofNat w b)).msb = decide (a< b) := by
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
    by_cases h : a< b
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
  | zero=> rfl
  | succ n ih=> rw [runAdd,ih];exact h
private theorem noEarly {w : ℕ} (L : BankProgram) (ω : ℕ→BitVec w) (c : BankConfig w) (n : ℕ)
    (done:¬BankCompleted L (bankRun L ω c n)) : ∀j≤ n,¬BankCompleted L (bankRun L ω c j) := by
  intro j hj block
  obtain ⟨v,hv⟩:=Nat.exists_eq_add_of_le hj
  apply done;rw [hv,runAdd,bankFixed L ω _ (blockedStep _ _ _ block)];exact block

private abbrev File (w:ℕ) := ℕ→BitVec w

private def plain : BankInstr→Bool
  | .core (.one _) | .core (.add _ _ _) | .core (.sub _ _ _) | .core (.udiv _ _ _)
  | .core (.mul _ _ _) | .core (.shl _ _ _) | .core (.shr _ _ _) => true
  | _=> false
private def eval {w : ℕ} (f:File w) : BankInstr→File w
  | .core (.one d)=> Function.update f d 1
  | .core (.add d x y)=> Function.update f d (f x+f y)
  | .core (.sub d x y)=> Function.update f d (f x-f y)
  | .core (.udiv d x y)=> Function.update f d (f x/f y)
  | .core (.mul d x y)=> Function.update f d (f x*f y)
  | .core (.shl d x y)=> Function.update f d (f x <<< (f y).toNat)
  | .core (.shr d x y)=> Function.update f d (f x >>> (f y).toNat)
  | _=> f
private def evalList {w : ℕ} (f:File w) (xs:BankProgram) := xs.foldl eval f
private theorem evalAppend {w : ℕ} (f : File w) (xs ys : BankProgram) :
    evalList f (xs++ys)=evalList (evalList f xs) ys :=List.foldl_append
private def Linked (L : BankProgram) (entry : ℕ) (frag : BankProgram) := ∀ j< frag.length,L[entry+j]?=frag[j]?
private theorem prefixLink {L x y : BankProgram} {e : ℕ} (h:Linked L e (x++y)) : Linked L e x := by
  intro i hi;exact (h i (by simp;omega)).trans (List.getElem?_append_left hi)
private theorem suffixLink {L x y : BankProgram} {e : ℕ} (h:Linked L e (x++y)) : Linked L (e+x.length) y := by
  intro i hi
  have t:=h (x.length+i) (by simp;omega)
  rw [List.getElem?_append_right (by omega)] at t
  simpa only [Nat.add_sub_cancel_left,Nat.add_assoc] using t

private theorem plainEval {w : ℕ} (L : BankProgram) (ω : ℕ→BitVec w) (c : BankConfig w) (op : BankInstr)
    (pc:L[c.cpu.pc]?=some op) (valid:plain op=true) :
    let d:=bankStep L ω c;d.cpu.pc=c.cpu.pc+1 ∧ d.cpu.mem=eval c.cpu.mem op ∧ d.cells=c.cells ∧
    d.cpu.input=c.cpu.input ∧ d.cpu.output=c.cpu.output ∧ d.cpu.coinPos=c.cpu.coinPos := by
  cases op with
  | core ins=> cases ins <;> simp [plain] at valid <;>
      simp [bankStep,step,pc,List.getElem?_map,BankInstr.coreOpcode,eval,Config.assign]
  | _=> simp [plain] at valid

private theorem straight {w : ℕ} (L : BankProgram) (ω : ℕ→BitVec w) (ops:BankProgram) (e : ℕ) (c : BankConfig w)
    (pc:c.cpu.pc=e) (link:Linked L e ops) (valid:∀op∈ops,plain op=true) :
    let d:=bankRun L ω c ops.length;d.cpu.pc=e+ops.length ∧ d.cpu.mem=evalList c.cpu.mem ops ∧
    d.cpu.input=c.cpu.input ∧ d.cpu.output=c.cpu.output ∧ d.cpu.coinPos=c.cpu.coinPos ∧
    ∀ j ≤ ops.length,(bankRun L ω c j).cells=c.cells := by
  induction ops generalizing e c with
  | nil=> simp [bankRun,evalList,pc]
  | cons i rest ih=>
    let d:=bankStep L ω c
    have first:L[c.cpu.pc]?=some i:=pc▸link 0 (by simp)
    obtain ⟨toPC,mem,toCells,inp,outp,coins⟩:=plainEval L ω c i first (valid i (by simp))
    have linked : Linked L (e+1) rest:=by
      intro j hj;have t:=link (j+1) (by simp;omega)
      simpa only [List.getElem?_cons_succ,show e+(j+1)=e+1+j by omega] using t
    obtain ⟨endPC,me,ins,outs,cs,trace⟩:=ih (e+1) d (toPC.trans (congrArg (·+1) pc)) linked (fun x hx=> valid x (by simp [hx]))
    have right (j : ℕ) : bankRun L ω c (j+1)=bankRun L ω d j := Function.iterate_succ_apply _ _ _
    dsimp only [List.length_cons];rw [right]
    refine ⟨endPC.trans (by omega),?_,ins.trans inp,outs.trans outp,cs.trans coins,?_⟩
    · change (bankRun L ω d rest.length).cpu.mem=evalList (eval c.cpu.mem i) rest
      exact me.trans (congrArg (fun f:File w=> evalList f rest) mem)
    · intro j hj;cases j with
      | zero=> rfl
      | succ j=> rw [right];exact (trace j (by omega)).trans toCells

private theorem markPlain (base n : ℕ) : ∀i∈mark base n,plain i=true := by
  intro i hi;obtain ⟨k,_,rfl⟩:=List.mem_map.mp hi;split <;> rfl

private theorem markFile {w : ℕ} (file : File w) (base n : ℕ) (lo:6 ≤ base) (hOne:file Reg.one=1) (hZero:file Reg.zero=0) :
    evalList file (mark base n)=fun i=> if base ≤ i ∧ i< base+n then (if i=base then 0-1 else 0) else file i := by
  induction n with
  | zero=> funext i;simp [mark,evalList]
  | succ n ih=>
    rw [mark,List.range_succ,List.map_append,evalAppend]
    change evalList (evalList file (mark base n)) [if n=0 then .core (.sub (base+n) Reg.zero Reg.one) else clear (base+n)]=_
    rw [ih]
    have f4:¬(base ≤ Reg.one ∧ Reg.one< base+n):=by unfold Reg.one;omega
    have f5:¬(base ≤ Reg.zero ∧ Reg.zero< base+n):=by unfold Reg.zero;omega
    funext j
    by_cases hz:n=0
    · subst n
      have empty (i : ℕ):¬(base ≤ i ∧ i < base):=by omega
      by_cases hj:j=base
      · subst j;simp [evalList,eval,Function.update,empty,hZero,hOne]
      · have out:¬(base ≤ j ∧ j < base+1):=by omega
        simp [hj,evalList,eval,Function.update,empty,hZero,hOne,out,show ¬(base ≤ j ∧ j ≤ base) by omega]
    · by_cases eq:j=base+n
      · subst j;simp [hz,evalList,eval,clear,copy,Function.update,hOne,hZero,f4,f5,show base+n≠base by omega]
      · by_cases inside:base ≤ j ∧ j < base+n
        · have extended:base ≤ j ∧ j < base+(n+1):=by omega
          simp [hz,eq,inside,extended,evalList,eval,clear,copy,Function.update,hOne,hZero,f4,f5]
        · have outside:¬(base ≤ j ∧ j < base+(n+1)):=by omega
          simp [hz,eq,inside,outside,evalList,eval,clear,copy,Function.update,hOne,hZero,f4,f5]

private theorem word {w x : ℕ} (h:x<2^w) : (BitVec.ofNat w x).toNat=x:=by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt h]
private def powerReg (counted : Bool) := if counted then Reg.logPower else Reg.m
private def boundReg (counted : Bool) := if counted then Reg.scale else Reg.frozenCount
private def loopBody (counted : Bool) (e leave : ℕ) : BankProgram :=
  [.core (.sub Reg.tmp (powerReg counted) (boundReg counted)),neg Reg.tmp (e+3),jump leave,
   .core (.add (powerReg counted) (powerReg counted) (powerReg counted))]++
    (if counted then [inc Reg.logNow] else [])++[jump e]
private def lenTick (counted : Bool) := if counted then 5 else 4
private structure LoopTrace {w} (counted : Bool) (L : BankProgram) (ω : ℕ → BitVec w) (s : BankConfig w)
    (steps addr p j : ℕ) : Prop where
  pc : (bankRun L ω s steps).cpu.pc=addr
  power : (bankRun L ω s steps).cpu.mem (powerReg counted)=BitVec.ofNat w p
  level : counted=true → (bankRun L ω s steps).cpu.mem Reg.logNow=BitVec.ofNat w j
  frame : ∀ r,r≠Reg.tmp → r≠powerReg counted → (counted=true → r≠Reg.logNow) →
    (bankRun L ω s steps).cpu.mem r=s.cpu.mem r
  input : (bankRun L ω s steps).cpu.input=s.cpu.input
  output : (bankRun L ω s steps).cpu.output=s.cpu.output
  coins : (bankRun L ω s steps).cpu.coinPos=s.cpu.coinPos
  cells : ∀ u≤ steps,(bankRun L ω s u).cells=s.cells
private theorem loopTest {w} (counted : Bool) (L : BankProgram) (ω : ℕ → BitVec w) (e leave : ℕ) (s : BankConfig w)
    (a b : ℕ) (code : Linked L e (loopBody counted e leave)) (pc : s.cpu.pc=e)
    (power : s.cpu.mem (powerReg counted)=BitVec.ofNat w a) (bound : s.cpu.mem (boundReg counted)=BitVec.ofNat w b)
    (af : a<2^(w-1)) (bf : b<2^(w-1)) :
    let tmp := BitVec.ofNat w a-BitVec.ofNat w b
    let x := put s (e+1) Reg.tmp tmp
    bankRun L ω s 1=x ∧ bankRun L ω s 2=go x (if a< b then e+3 else e+2) := by
  let v := BitVec.ofNat w a - BitVec.ofNat w b
  let x := put s (e+1) Reg.tmp v
  have t0 : L[e]?=some (.core (.sub Reg.tmp (powerReg counted) (boundReg counted))) := by
    simpa [loopBody] using code 0 (by simp [loopBody])
  have t1 : L[e+1]?=some (neg Reg.tmp (e+3)) := by simpa [loopBody] using code 1 (by simp [loopBody])
  have ex : bankRun L ω s 1=x := subAt pc t0 v (by simp [power,bound,v])
  have sg : (x.cpu.mem Reg.tmp).msb=decide (a< b) := by simpa [x,v] using smallDiff a b af bf
  have b1 := branchAt (c:=x) (ω:=ω) (show x.cpu.pc=e+1 from rfl) t1 (decide (a< b)) sg
  refine ⟨ex,?_⟩;by_cases lt : a< b <;> simpa [lt,Nat.add_assoc,x,v] using next ex b1
private theorem loop_stop {w} (counted : Bool) (L : BankProgram) (ω : ℕ → BitVec w) (e leave : ℕ) (s : BankConfig w)
    (a b j : ℕ) (code : Linked L e (loopBody counted e leave)) (pc : s.cpu.pc=e)
    (power : s.cpu.mem (powerReg counted)=BitVec.ofNat w a) (bound : s.cpu.mem (boundReg counted)=BitVec.ofNat w b)
    (level : counted=true → s.cpu.mem Reg.logNow=BitVec.ofNat w j)
    (af : a<2^(w-1)) (bf : b<2^(w-1)) (stop : b≤ a) : LoopTrace counted L ω s 3 leave a j := by
  have ⟨one,two⟩ := loopTest counted L ω e leave s a b code pc power bound af bf
  rw [if_neg (by omega)] at two
  have ins : L[e+2]?=some (jump leave) := by simpa [loopBody] using code 2 (by simp [loopBody])
  have three := next two (jumpAt (ω:=ω) rfl ins)
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [three];rfl
  · rw [three];cases counted <;> simpa [powerReg] using power
  · intro y;rw [three];simpa using level y
  · intro r hr _ _;rw [three];simp [hr]
  · rw [three];rfl
  · rw [three];rfl
  · rw [three];rfl
  · intro u hu;interval_cases u <;> first | rfl | rw [one];rfl | rw [two];rfl | rw [three];rfl
private theorem loop_more {w} (counted : Bool) (L : BankProgram) (ω : ℕ → BitVec w) (e leave : ℕ) (s : BankConfig w)
    (b j : ℕ) (code : Linked L e (loopBody counted e leave)) (pc : s.cpu.pc=e)
    (power : s.cpu.mem (powerReg counted)=BitVec.ofNat w (2^j)) (bound : s.cpu.mem (boundReg counted)=BitVec.ofNat w b)
    (level : counted=true → s.cpu.mem Reg.logNow=BitVec.ofNat w j) (one : s.cpu.mem Reg.one=1)
    (bf : b<2^(w-1)) (lt : 2^j< b) : LoopTrace counted L ω s (lenTick counted) e (2^(j+1)) (j+1) := by
  let x := put s (e+1) Reg.tmp (BitVec.ofNat w (2^j)-BitVec.ofNat w b)
  let y := go x (e+3)
  let z := put y (e+4) (powerReg counted) (BitVec.ofNat w (2^(j+1)))
  obtain ⟨r1,r2⟩ := loopTest counted L ω e leave s (2^j) b code pc power bound (by omega) bf
  rw [if_pos lt] at r2
  have two : bankRun L ω s 2=y := r2
  have t3 : L[e+3]?=some (.core (.add (powerReg counted) (powerReg counted) (powerReg counted))) := by
    simpa [loopBody] using code 3 (by simp [loopBody])
  have ypow : y.cpu.mem (powerReg counted)=BitVec.ofNat w (2^j) := by
    cases counted <;> simpa [y,x,powerReg] using power
  have equal : y.cpu.mem (powerReg counted)+y.cpu.mem (powerReg counted)=BitVec.ofNat w (2^(j+1)) := by
    rw [ypow,BitVec.ofNat_add_ofNat,pow_succ,Nat.mul_two]
  have r3 : bankRun L ω s 3=z := next two (addAt (c:=y) (ω:=ω) rfl t3 _ equal)
  cases counted with
  | false =>
    have t4 : L[e+4]?=some (jump e) := by simpa [loopBody] using code 4 (by simp [loopBody])
    have r4 := next r3 (jumpAt (c:=z) (ω:=ω) rfl t4)
    change LoopTrace false L ω s 4 e _ _
    refine ⟨?_,?_,by simp,?_,?_,?_,?_,?_⟩
    · rw [r4];rfl
    · rw [r4];simp [z]
    · intro r hr hp _;rw [r4];simp [z,y,x,hr,hp]
    · rw [r4];rfl
    · rw [r4];rfl
    · rw [r4];rfl
    · intro u hu;interval_cases u <;> first | rfl | rw [r1];rfl | rw [r2];rfl | rw [r3];rfl | rw [r4];rfl
  | true =>
    have t4 : L[e+4]?=some (inc Reg.logNow) := by simpa [loopBody] using code 4 (by simp [loopBody])
    have t5 : L[e+5]?=some (jump e) := by simpa [loopBody] using code 5 (by simp [loopBody])
    have readNow : z.cpu.mem Reg.logNow=BitVec.ofNat w j := by simpa [z,y,x,powerReg] using level rfl
    have readOne : z.cpu.mem Reg.one=1 := by simpa [z,y,x,powerReg] using one
    let d := put z (e+5) Reg.logNow (BitVec.ofNat w (j+1))
    have r4 : bankRun L ω s 4=d := next r3 (addAt (c:=z) (ω:=ω) rfl t4 _ (by rw [readNow,readOne];exact BitVec.ofNat_add_ofNat _ 1))
    have r5 := next r4 (jumpAt (c:=d) (ω:=ω) rfl t5)
    change LoopTrace true L ω s 5 e _ _
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
    · rw [r5];rfl
    · rw [r5];simp [d,z,powerReg,Reg.logNow,Reg.logPower]
    · intro _;rw [r5];simp [d]
    · intro r hr hp hn;rw [r5];simp [d,z,y,x,hr,hp,hn rfl]
    · rw [r5];rfl
    · rw [r5];rfl
    · rw [r5];rfl
    · intro u hu;interval_cases u <;> first | rfl | rw [r1];rfl | rw [r2];rfl | rw [r3];rfl | rw [r4];rfl | rw [r5];rfl
private theorem appendTrace {w} (counted : Bool) (L : BankProgram) (ω : ℕ → BitVec w) (s : BankConfig w)
    {t u addr mid p j p' j'} (a : LoopTrace counted L ω s t mid p j)
    (b : LoopTrace counted L ω (bankRun L ω s t) u addr p' j') : LoopTrace counted L ω s (t+u) addr p' j' := by
  constructor
  · rw [runAdd];exact b.pc
  · rw [runAdd];exact b.power
  · rw [runAdd];exact b.level
  · intro r h1 h2 h3;rw [runAdd,b.frame r h1 h2 h3,a.frame r h1 h2 h3]
  · rw [runAdd,b.input,a.input]
  · rw [runAdd,b.output,a.output]
  · rw [runAdd,b.coins,a.coins]
  · intro z hz;by_cases h : z≤ t
    · exact a.cells z h
    · have eq : z=t+(z-t) := by omega
      rw [eq,runAdd,b.cells (z-t) (by omega)];exact a.cells t le_rfl
private theorem loop_run {w} (counted : Bool) (L : BankProgram) (ω : ℕ → BitVec w) (e leave b : ℕ)
    (code : Linked L e (loopBody counted e leave)) (bf : 2^(Nat.clog 2 b)<2^(w-1)) (j : ℕ) (le : j≤ Nat.clog 2 b)
    (s : BankConfig w) (pc : s.cpu.pc=e) (power : s.cpu.mem (powerReg counted)=BitVec.ofNat w (2^j))
    (bound : s.cpu.mem (boundReg counted)=BitVec.ofNat w b) (level : counted=true → s.cpu.mem Reg.logNow=BitVec.ofNat w j)
    (one : s.cpu.mem Reg.one=1) :
    LoopTrace counted L ω s (lenTick counted*(Nat.clog 2 b-j)+3) leave (2^(Nat.clog 2 b)) (Nat.clog 2 b) := by
  have bs := (Nat.le_pow_clog (by decide : 1<2) b).trans_lt bf
  by_cases eq : j=Nat.clog 2 b
  · subst j;simp only [Nat.sub_self,Nat.mul_zero,Nat.zero_add]
    exact loop_stop counted L ω e leave s _ b _ code pc power bound level bf bs (Nat.le_pow_clog (by decide) b)
  · have lt : j< Nat.clog 2 b := by omega
    let t := lenTick counted
    let d := bankRun L ω s t
    have step := loop_more counted L ω e leave s b j code pc power bound level one bs ((Nat.lt_clog_iff_pow_lt (by decide : 1<2)).mp lt)
    have ub : d.cpu.mem (boundReg counted)=BitVec.ofNat w b := by
      exact (step.frame _ (by cases counted <;> decide) (by cases counted <;> decide) (by cases counted <;> decide)).trans bound
    have ux : d.cpu.mem Reg.one=1 :=
      (step.frame _ (by decide) (by cases counted <;> decide) (by cases counted <;> decide)).trans one
    have rest := loop_run counted L ω e leave b code bf (j+1) (by omega) d step.pc step.power ub step.level ux
    have h : Nat.clog 2 b-j=Nat.clog 2 b-(j+1)+1 := by omega
    rw [h,Nat.mul_add,Nat.mul_one,show lenTick counted*(Nat.clog 2 b-(j+1))+lenTick counted+3 =
      lenTick counted+(lenTick counted*(Nat.clog 2 b-(j+1))+3) by omega]
    exact appendTrace counted L ω s step rest
termination_by Nat.clog 2 b-j
open LaunchImage (Image)
private abbrev vi {w} (c : BankConfig w) := LaunchImage.view c
private structure Travel {w} (L : BankProgram) (ω : ℕ → BitVec w) (s d : BankConfig w) (t extra : ℕ) : Prop where
  reached : bankRun L ω s t=d
  input : d.cpu.input=s.cpu.input
  output : d.cpu.output=s.cpu.output
  coins : d.cpu.coinPos=s.cpu.coinPos
  space : ∀j≤ t,(bankRun L ω s j).cells.support.card≤ s.cells.support.card+extra
private theorem Travel.then {w L} {ω : ℕ → BitVec w} {s d v : BankConfig w} {t u x y} (a : Travel L ω s d t x)
    (b : Travel L ω d v u y) : Travel L ω s v (t+u) (x+y) := by
  refine ⟨by rw [runAdd,a.reached,b.reached],b.input.trans a.input,b.output.trans a.output,b.coins.trans a.coins,?_⟩
  intro j hj;by_cases early : j≤ t
  · have := a.space j early;omega
  · have eq : j=t+(j-t) := by omega
    rw [eq,runAdd,a.reached]
    have hb := b.space (j-t) (by omega)
    have ha := a.space t le_rfl;rw [a.reached] at ha;omega
private theorem Travel.cast {w L} {ω : ℕ → BitVec w} {s d : BankConfig w} {t x t' x'} (a : Travel L ω s d t x)
    (et:t=t') (ex:x≤ x') : Travel L ω s d t' x' := by
  subst t';exact ⟨a.reached,a.input,a.output,a.coins,fun j h => le_trans (a.space j h) (by omega)⟩
private theorem jumpTrip {w} (L : BankProgram) (ω : ℕ → BitVec w) (s : BankConfig w) (e leave : ℕ)
    (pc : s.cpu.pc=e) (ins : L[e]?=some (jump leave)) : Travel L ω s (go s leave) 1 0 := by
  have one : bankRun L ω s 1=go s leave := jumpAt pc ins
  exact ⟨one,rfl,rfl,rfl,fun j hj => by interval_cases j <;> first | exact Nat.le_refl _ | rw [one];exact Nat.le_refl _⟩
private def legal : BankInstr → Bool
  | .core (.one _) | .core (.add ..) | .core (.sub ..) | .core (.mul ..) | .core (.udiv ..) | .put _ (.lit _) _ | .count .. => true
  | _ => false
private def puts : BankProgram → ℕ
  | [] => 0
  | .put .. :: xs => 1+puts xs
  | _ :: xs => puts xs
private theorem exec_one {w} (L : BankProgram) (ω : ℕ → BitVec w) (s : BankConfig w) (op : BankInstr)
    (link : L[s.cpu.pc]?=some op) (valid : legal op=true) :
    let d:=bankStep L ω s
    d.cpu.pc=s.cpu.pc+1 ∧ vi d=LaunchImage.execLine (vi s) op ∧
    Travel L ω s d 1 (puts [op]) := by
  have card (b x a : ℕ) : (s.cells.update (b,x) (s.cpu.mem a)).support.card≤ s.cells.support.card+1 :=
    (Finset.card_le_card (Finsupp.support_update_subset ..)).trans (Finset.card_insert_le _ _)
  have ex : bankRun L ω s 1=bankStep L ω s := rfl
  cases op with
  | core ins =>
    cases ins <;> simp [legal] at valid <;>
      refine ⟨?_,?_,ex,?_,?_,?_,?_⟩ <;> first
      | intros j hj;interval_cases j <;> simp [ex,puts,bankRun,bankStep,step,link,List.getElem?_map,BankInstr.coreOpcode,Config.assign]
      | simp [bankStep,step,link,List.getElem?_map,BankInstr.coreOpcode,vi,LaunchImage.view,LaunchImage.execLine,LaunchImage.Image.write,Config.assign]
  | put b key a =>
    cases key with
    | reg => simp [legal] at valid
    | lit x =>
      refine ⟨?_,?_,ex,?_,?_,?_,?_⟩ <;> first
      | intros j hj;interval_cases j <;> simp [ex,puts,bankRun,bankStep,link,BankKey.eval,card]
      | simp [bankStep,link,vi,LaunchImage.view,LaunchImage.execLine,BankKey.eval]
  | count b r =>
    refine ⟨?_,?_,ex,?_,?_,?_,?_⟩ <;> first
    | intros j hj;interval_cases j <;> simp [ex,puts,bankRun,bankStep,link,Config.assign]
    | simp [bankStep,link,vi,LaunchImage.view,LaunchImage.execLine,LaunchImage.Image.write,LaunchImage.Image.bankCount,bankKeys,Config.assign]
  | _ => simp [legal] at valid
private theorem straightTrip {w} (L : BankProgram) (ω : ℕ → BitVec w) (ops : BankProgram) (e : ℕ) (s : BankConfig w)
    (pc : s.cpu.pc=e) (link : Linked L e ops) (valid : ∀ op∈ops,legal op=true) :
    ∃ d, Travel L ω s d ops.length (puts ops) ∧ d.cpu.pc=e+ops.length ∧ vi d=LaunchImage.execute (vi s) ops := by
  induction ops generalizing s e with
  | nil =>
    refine ⟨s,⟨rfl,rfl,rfl,rfl,?_⟩,by simpa using pc,rfl⟩
    intro j hj
    have hz : j=0 := by simpa using hj
    subst j
    exact Nat.le_refl _
  | cons op ops ih =>
    let d := bankStep L ω s
    have code : L[s.cpu.pc]?=some op := pc ▸ link 0 (by simp)
    obtain ⟨dp,di,dt⟩ := exec_one L ω s op code (valid _ (by simp))
    have tl : Linked L (e+1) ops := by
      intro j hj;have t:=link (j+1) (by simp;omega)
      simpa only [List.getElem?_cons_succ,show e+(j+1)=e+1+j by omega] using t
    obtain ⟨v,vt,vp,vm⟩ := ih (e+1) d (dp.trans (congrArg (·+1) pc)) tl (fun x hx=> valid x (by simp [hx]))
    refine ⟨v,(dt.then vt).cast (by simp;omega) (by cases op <;> simp [puts]),by simp;omega,?_⟩
    change vi v=LaunchImage.execute (LaunchImage.execLine (vi s) op) ops
    exact vm.trans (congrArg (fun z => LaunchImage.execute z ops) di)
private theorem blockTrip {w} (L : BankProgram) (ω : ℕ → BitVec w) (ops : BankProgram) (e leave : ℕ) (s : BankConfig w)
    (pc : s.cpu.pc=e) (link : Linked L e (ops++[jump leave])) (valid : ∀ op∈ops,legal op=true) :
    ∃ d, Travel L ω s d (ops.length+1) (puts ops) ∧ d.cpu.pc=leave ∧ vi d=LaunchImage.execute (vi s) ops := by
  obtain ⟨d,tr,dp,im⟩ := straightTrip L ω ops e s pc (prefixLink link) valid
  have ji := suffixLink link 0 (by simp)
  have jt := jumpTrip L ω d _ leave dp (by simpa using ji)
  exact ⟨go d leave,(tr.then jt).cast rfl (by omega),rfl,im⟩
private theorem markTrip {w} (L : BankProgram) (ω : ℕ → BitVec w) (s : BankConfig w) (e b n : ℕ)
    (pc : s.cpu.pc=e) (link : Linked L e (mark b n)) (lo : 6≤b) (one : s.cpu.mem Reg.one=1) (zero : s.cpu.mem Reg.zero=0) :
    ∃ d, Travel L ω s d n 0 ∧ d.cpu.pc=e+n ∧ vi d=LaunchImage.markFile (vi s) b n := by
  have hn : (mark b n).length=n := by simp [mark]
  obtain ⟨p,m,i,o,k,c⟩:= straight L ω (mark b n) e s pc link (markPlain b n)
  rw [hn] at p m i o k c
  refine ⟨_,⟨rfl,i,o,k,fun j h=> by rw [c j h];omega⟩,p,?_⟩
  unfold vi LaunchImage.view LaunchImage.markFile
  congr 1
  · exact m.trans (markFile _ b n lo one zero)
  · exact c n le_rfl
private theorem chooseTrip {w} (L : BankProgram) (ω : ℕ → BitVec w) (s : BankConfig w) (e r : ℕ) (loc : Label→ℕ)
    (label : Fin 3→Label) (b : Fin 3) (pc : s.cpu.pc=e) (link : Linked L e (choose r loc label))
    (fit : 2<2^(w-1)) (reg : s.cpu.mem r=BitVec.ofNat w b.val) (one : s.cpu.mem Reg.one=1) :
    ∃ d t z, t≤5 ∧ Travel L ω s d t 0 ∧ d.cpu.pc=loc (label b) ∧ vi d=(vi s).write Reg.tmp z := by
  have op0:=link 0 (by simp [choose]);have op1:=link 1 (by simp [choose]);have op2:=link 2 (by simp [choose]);have op3:=link 3 (by simp [choose]);have op4:=link 4 (by simp [choose])
  simp [choose] at op0 op1 op2 op3 op4
  let v:=BitVec.ofNat w b.val-1
  let a:=put s (e+1) Reg.tmp v
  have t1 : bankRun L ω s 1=a := subAt pc op0 _ (by rw [reg,one])
  have sg : (a.cpu.mem Reg.tmp).msb=decide (b.val<1) := by simpa [a,v] using smallDiff (w:=w) b.val 1 (by omega) (by omega)
  have t2 := next t1 (branchAt (c:=a) (ω:=ω) rfl op1 _ sg)
  by_cases bz : b.val=0
  · have eq : b=0 := Fin.ext bz
    subst b;simp at t2
    refine ⟨_,2,v,by decide,⟨t2,rfl,rfl,rfl,?_⟩,rfl,rfl⟩
    intro u hu;interval_cases u <;> first | exact Nat.le_refl _ | rw [t1];exact Nat.le_refl _ | rw [t2];exact Nat.le_refl _
  · have f : ¬b.val<1 := by omega
    simp only [decide_eq_false f,Bool.false_eq_true,if_false] at t2
    let c:=go a (e+2)
    have tc : bankRun L ω s 2=c := t2
    let d:=put c (e+3) Reg.tmp (v-1)
    have td : bankRun L ω s 3=d := next tc (subAt (c:=c) (ω:=ω) rfl op2 _ (by simp [c,a,one,Reg.one,Reg.tmp]))
    have hv : v=BitVec.ofNat w (b.val-1) := by
      change BitVec.ofNat w b.val-BitVec.ofNat w 1=_
      conv_lhs => lhs;rw [show b.val=b.val-1+1 by omega,←BitVec.ofNat_add_ofNat]
      simp
    have sg2 : (d.cpu.mem Reg.tmp).msb=decide (b.val<2) := by
      calc
        _ = decide (b.val-1<1) := by simpa [d,hv] using smallDiff (w:=w) (b.val-1) 1 (by omega) (by omega)
        _ = _ := by rw [decide_eq_decide];omega
    have te := next td (branchAt (c:=d) (ω:=ω) rfl op3 _ sg2)
    have im : vi d=(vi s).write Reg.tmp (v-1) := by simp [vi,d,c,a,go,put,Config.assign,LaunchImage.view,LaunchImage.Image.write,Function.update_idem]
    by_cases bo : b.val=1
    · have eq : b=1 := Fin.ext bo
      subst b;simp at te
      refine ⟨_,4,v-1,by decide,⟨te,rfl,rfl,rfl,?_⟩,rfl,im⟩
      intro u hu;interval_cases u <;> first | exact Nat.le_refl _ | rw [t1];exact Nat.le_refl _ | rw [tc];exact Nat.le_refl _ | rw [td];exact Nat.le_refl _ | rw [te];exact Nat.le_refl _
    · have eq : b=2 := Fin.ext (by change b.val=2;omega)
      subst b;simp at te
      have tf := next te (jumpAt (ω:=ω) (show (go d ((e+3)+1)).cpu.pc=e+4 from rfl) op4)
      refine ⟨_,5,v-1,by decide,⟨tf,rfl,rfl,rfl,?_⟩,rfl,im⟩
      intro u hu;interval_cases u <;> first | exact Nat.le_refl _ | rw [t1];exact Nat.le_refl _ | rw [tc];exact Nat.le_refl _ | rw [td];exact Nat.le_refl _ | rw [te];exact Nat.le_refl _ | rw [tf];exact Nat.le_refl _
private theorem loopTrip {w} {L} {ω : ℕ → BitVec w} {s : BankConfig w} {ct t pc p j}
    (h : LoopTrace ct L ω s t pc p j) :
    let d:=bankRun L ω s t
    let b:=(vi s).write (powerReg ct) (BitVec.ofNat w p)
    let c:=if ct then b.write Reg.logNow (BitVec.ofNat w j) else b
    Travel L ω s d t 0 ∧ vi d=c.write Reg.tmp (d.cpu.mem Reg.tmp) := by
  refine ⟨⟨rfl,h.input,h.output,h.coins,fun u hu=>by rw [h.cells u hu];omega⟩,?_⟩
  unfold vi LaunchImage.view LaunchImage.Image.write
  cases ct <;> congr 1 <;> first | exact h.cells t le_rfl | funext r
  · by_cases hr : r=Reg.tmp
    · subst r;simp
    by_cases hp : r=powerReg false
    · subst r;simpa [powerReg,Reg.m,Reg.tmp] using h.power
    · simpa [hr,hp] using h.frame r hr hp (by simp)
  · by_cases hr : r=Reg.tmp
    · subst r;simp
    by_cases hp : r=powerReg true
    · subst r;simpa [powerReg,Reg.logNow,Reg.logPower,Reg.tmp] using h.power
    by_cases hn : r=Reg.logNow
    · subst r;simpa [hr] using h.level rfl
    · simpa [hr,hp,hn] using h.frame r hr hp (by simp [hn])
open LaunchImage
private theorem eraseSeedTmp {w} (b : Image w) (v : BitVec w) : execute (b.write Reg.tmp v) seedOps=execute b seedOps := by
  let suffix : BankProgram := seedOps.drop 2
  change execute (execLine (execLine (b.write Reg.tmp v) (virtualWord 20 Reg.seven)) (.core (.mul Reg.tmp Reg.m Reg.seven))) suffix=execute (execLine (execLine b (virtualWord 20 Reg.seven)) (.core (.mul Reg.tmp Reg.m Reg.seven))) suffix
  congr 1
  simp [execLine,virtualWord,Image.write,Reg.seven,Reg.m,Reg.tmp,Function.update_idem]
private theorem eraseQuotaTmp {w} (b : Image w) (v : BitVec w) : execute (b.write Reg.tmp v) quotaOps=execute b quotaOps := by
  simp [execute,quotaOps,execLine,Image.write,Reg.tmp,Reg.one,Reg.logNow,Function.update_idem]
private theorem eraseMeasureTmp {w} (b : Image w) (v : BitVec w) (ret : Fin 3) : execute (b.write Reg.tmp v) (measureOps ret)=execute b (measureOps ret) := by
  simp [execute,measureOps,execLine,Image.write,Image.bankCount,Function.update_idem]
private theorem markTmp {w} (b : Image w) (v : BitVec w) (base n : ℕ) (lo : Reg.tmp<base) :
    LaunchImage.markFile (b.write Reg.tmp v) base n=(LaunchImage.markFile b base n).write Reg.tmp v := by
  unfold LaunchImage.markFile Image.write;congr 1;funext r;by_cases eq : r=Reg.tmp
  · subst r;simp [show ¬base≤Reg.tmp by omega]
  · simp [eq]
private def dest : BankInstr → Option ℕ
  | .core (.one d) | .core (.add d ..) | .core (.sub d ..) | .core (.mul d ..) | .core (.udiv d ..) | .count _ d => some d
  | _ => none
private theorem keepLine {w} (a : Image w) (i : BankInstr) (r : ℕ) (h : dest i ≠some r) : (execLine a i).mem r=a.mem r := by
  cases i with
  | core ins => cases ins <;> simp_all [dest,execLine,Image.write,ne_comm]
  | put b k x => cases k <;> rfl
  | _ => simp_all [dest,execLine,Image.write,ne_comm]
private theorem keepReg {w} (a : Image w) (ops : BankProgram) (r : ℕ) (h : ∀ i∈ops,dest i≠some r) : (execute a ops).mem r=a.mem r := by
  induction ops generalizing a with
  | nil => rfl
  | cons i l ih => change (execute (execLine a i) l).mem r=_;rw [ih _ (by aesop),keepLine _ _ _ (h _ (by simp))]
private structure Clocks {w} (a : Image w) (s : ℕ) (bg ret : Fin 3) : Prop where
  one : a.mem Reg.one=1
  zero : a.mem Reg.zero=0
  scale : a.mem Reg.scale=BitVec.ofNat w s
  background : a.mem Reg.background=BitVec.ofNat w bg.val
  retired : a.mem Reg.retired=BitVec.ofNat w ret.val
private def ctl : List ℕ := [Reg.one,Reg.zero,Reg.scale,Reg.background,Reg.retired]
private theorem clocks_congr {w} {a b : Image w} {s bg ret} (c : Clocks a s bg ret) (eq : ∀ r∈ctl,b.mem r=a.mem r) : Clocks b s bg ret := by
  constructor <;> exact (eq _ (by decide)).trans (by first | exact c.one | exact c.zero | exact c.scale | exact c.background | exact c.retired)
private theorem Clocks.exec {w} {a : Image w} {s bg ret} (c : Clocks a s bg ret) (ops : BankProgram)
    (ok : ∀i∈ops,∀r∈ctl,dest i≠some r) : Clocks (execute a ops) s bg ret := clocks_congr c fun r h=> keepReg _ _ _ (fun i hi=>ok i hi r h)
private theorem Clocks.set {w} {a : Image w} {s bg ret} (c : Clocks a s bg ret) (r : ℕ) (z : BitVec w) (nr : r∉ctl) : Clocks (a.write r z) s bg ret := by
  apply clocks_congr c;intro x hx;have ne : x≠r := fun h=>nr (h ▸ hx);simp [Image.write,ne]
private theorem Clocks.marked {w} {a : Image w} {s bg ret} (c : Clocks a s bg ret) (b n : ℕ) (hb : 48≤b) : Clocks (LaunchImage.markFile a b n) s bg ret := by
  apply clocks_congr c;intro x hx;have small : x≤47 := by simp [ctl] at hx;rcases hx with h|h|h|h|h <;> subst x <;> decide
  simp [LaunchImage.markFile,show ¬b≤x by omega]
private theorem markBlock {w} {L} {ω : ℕ → BitVec w} (s : BankConfig w) (e leave b n : ℕ) (pc : s.cpu.pc=e)
    (link : Linked L e (mark b n++[jump leave])) (lo : 6≤b) (one : s.cpu.mem Reg.one=1) (zero : s.cpu.mem Reg.zero=0) :
    ∃ d, Travel L ω s d (n+1) 0 ∧ d.cpu.pc=leave ∧ vi d=LaunchImage.markFile (vi s) b n := by
  obtain ⟨d,t,p,i⟩:=markTrip L ω s e b n pc (prefixLink link) lo one zero
  have j:=suffixLink link 0 (by simp)
  have jt:=jumpTrip L ω d _ leave p (by simpa [mark] using j)
  exact ⟨_,(t.then jt).cast rfl (by decide),rfl,i⟩
private theorem finalPhase {w} (R : Program) (cap slice : ℕ) (loc : Label→ℕ) (L : BankProgram) (ω : ℕ → BitVec w)
    (link : ∀ l,Linked L (loc l) (block R cap slice loc l)) (u : BankConfig w) (a : Image w) (v : BitVec w)
    (s : ℕ) (bg ret : Fin 3) (pc : u.cpu.pc=loc .quotaFinish) (ui : vi u=a.write Reg.tmp v) (c : Clocks a s bg ret)
    (fit : 2<2^(w-1)) :
    ∃ d t,t≤ seededSnapshot.length+R.length+18 ∧ Travel L ω u d t 0 ∧ d.cpu.pc=loc .waitInput ∧
      vi d=execute (LaunchImage.markFile (LaunchImage.markFile (execute a quotaOps) (workerMarks R) seededSnapshot.length)
        (sourceMarks R bg) R.length) (measureOps ret) ∧ ∀ j<t,¬BankCompleted L (bankRun L ω u j) := by
  let n:=seededSnapshot.length
  let wb:=workerMarks R
  let sb:=sourceMarks R bg
  have wh : 48≤wb := by dsimp [wb,workerMarks];omega
  have sh : 48≤ sb := by dsimp [sb,sourceMarks];omega
  have lq : Linked L (loc .quotaFinish) (quotaOps++(mark wb n++[jump (loc .markBackground)])) := by
    rw [←List.append_assoc];exact link .quotaFinish
  obtain ⟨d1,t1,p1,i1⟩:=straightTrip L ω quotaOps _ u pc (prefixLink lq) (by decide)
  rw [ui,eraseQuotaTmp] at i1
  have c1:=c.exec quotaOps (by decide)
  have c1' : Clocks (vi d1) s bg ret := i1 ▸ c1
  obtain ⟨d2,t2,p2,i2⟩:=markBlock (ω:=ω) d1 _ _ wb n p1 (suffixLink lq) (by omega) c1'.one c1'.zero
  rw [i1] at i2
  have c2:=c1.marked wb n wh
  have c2' : Clocks (vi d2) s bg ret := i2 ▸ c2
  obtain ⟨d3,b3,z3,h3,t3,p3,i3⟩:=chooseTrip L ω d2 _ Reg.background loc Label.resetImage bg p2 (link .markBackground) fit c2'.background c2'.one
  rw [i2] at i3
  have c3' : Clocks (vi d3) s bg ret := i3 ▸ c2.set Reg.tmp z3 (by decide)
  obtain ⟨d4,t4,p4,i4⟩:=markBlock (ω:=ω) d3 _ _ sb R.length p3 (link (.resetImage bg)) (by omega) c3'.one c3'.zero
  rw [i3,markTmp _ _ _ _ (by change 24<sb;omega)] at i4
  have c4:=c2.marked sb R.length sh
  have c4' : Clocks (vi d4) s bg ret := i4 ▸ c4.set Reg.tmp z3 (by decide)
  obtain ⟨d5,b5,z5,h5,t5,p5,i5⟩:=chooseTrip L ω d4 _ Reg.retired loc Label.measureImage ret p4 (link .measure) fit c4'.retired c4'.one
  let ops:=measureOps ret
  have lm : Linked L (loc (.measureImage ret)) (ops++[jump (loc .waitInput)]) := link (.measureImage ret)
  obtain ⟨d6,t6,p6,i6⟩:=straightTrip L ω ops _ d5 p5 (prefixLink lm) (by intro i hi;simp [ops,measureOps] at hi;rcases hi with h|h|h <;> subst i <;> rfl)
  have lj:L[loc (.measureImage ret)+ops.length]?=some (jump (loc .waitInput)) := by simpa using suffixLink lm 0 (by simp)
  have t7:=jumpTrip L ω d6 _ _ p6 lj
  have all6:=(((((t1.then t2).then t3).then t4).then t5).then t6)
  have all7:=all6.then t7
  have ql : quotaOps.length=2 := rfl
  have ml : ops.length=3 := rfl
  refine ⟨_,_,by dsimp only [n] at *;omega,all7.cast rfl (by rfl),rfl,?_,?_⟩
  · change vi d6=_;rw [i6,i5,i4];exact (eraseMeasureTmp _ _ _).trans (eraseMeasureTmp _ _ _)
  · intro j hj;apply noEarly L ω u _ _ j (Nat.le_of_lt_succ hj)
    rw [all6.reached];intro ⟨⟨r,h⟩,_⟩;rw [p6,lj] at h;cases h
private theorem seedInit {w} (a : Image w) (one : a.mem Reg.one=1) (zero : a.mem Reg.zero=0) :
    (execute a seedOps).mem Reg.logNow=0 ∧ (execute a seedOps).mem Reg.logPower=1 := by
  let first:=seedOps.take 14
  have eq : seedOps=first++[clear Reg.logNow,copy Reg.logPower Reg.one] := rfl
  have ko : (execute a first).mem Reg.one=1 := (keepReg a first _ (by decide)).trans one
  have kz : (execute a first).mem Reg.zero=0 := (keepReg a first _ (by decide)).trans zero
  rw [eq];unfold execute;rw [List.foldl_append];change (execute (execute a first) _).mem _=_ ∧ (execute (execute a first) _).mem _=_
  simp [execute,execLine,clear,copy,Image.write,Reg.logPower,Reg.logNow,Reg.one,Reg.zero] at ko kz ⊢
  simp_all
private theorem mainPhase {w} (R : Program) (cap slice : ℕ) (loc : Label→ℕ) (L : BankProgram) (ω : ℕ → BitVec w)
    (link : ∀ l,Linked L (loc l) (block R cap slice loc l)) (u : BankConfig w) (a : Image w) (s f : ℕ) (bg ret : Fin 3)
    (pc : u.cpu.pc=loc .launch) (ui : vi u=a) (ctrl : Clocks a s bg ret) (frozen : a.mem Reg.frozenCount=BitVec.ofNat w f)
    (ff : 2^Nat.clog 2 f<2^(w-1)) (sf : 2^Nat.clog 2 s<2^(w-1)) (fit : 2<2^(w-1)) :
    ∃ d t,t≤ seededSnapshot.length+R.length+56+5*(Nat.clog 2 f+Nat.clog 2 s) ∧ Travel L ω u d t 10 ∧ d.cpu.pc=loc .waitInput ∧
      vi d=result R false a f s bg ret ∧ ∀ j<t,¬BankCompleted L (bankRun L ω u j) := by
  let b:=execute a launchOps
  obtain ⟨d1,t1,p1,i1⟩:=blockTrip L ω launchOps _ _ u pc (link .launch) (by decide)
  rw [ui] at i1
  have cb : Clocks b s bg ret:=ctrl.exec launchOps (by decide)
  have cm : b.mem Reg.m=1 := by
    let first:=launchOps.take 13
    have eq: launchOps=first++[copy Reg.m Reg.one] := rfl
    have ko: (execute a first).mem Reg.one=1 := (keepReg a first _ (by decide)).trans ctrl.one
    have kz: (execute a first).mem Reg.zero=0 := (keepReg a first _ (by decide)).trans ctrl.zero
    dsimp only [b];rw [eq];unfold execute;rw [List.foldl_append];change (execute a first).mem Reg.one+(execute a first).mem Reg.zero=1
    rw [ko,kz,add_zero]
  have bf : b.mem Reg.frozenCount=BitVec.ofNat w f := (keepReg _ _ _ (by decide)).trans frozen
  have c1 : Clocks (vi d1) s bg ret := i1 ▸ cb
  have pow1 : d1.cpu.mem (powerReg false)=BitVec.ofNat w (2^0) := by change (vi d1).mem Reg.m=_;rw [i1];simpa using cm
  have bd1 : d1.cpu.mem (boundReg false)=BitVec.ofNat w f := by change (vi d1).mem Reg.frozenCount=_;rw [i1];exact bf
  have h2:=loop_run false L ω _ _ f (link .logs) ff 0 (Nat.zero_le _) d1 p1 pow1 bd1 (by simp) c1.one
  obtain ⟨t2,i2⟩:=loopTrip h2
  rw [i1] at i2
  let cp := b.write Reg.m (BitVec.ofNat w (2^Nat.clog 2 f))
  have cc : Clocks cp s bg ret := cb.set _ _ (by decide)
  obtain ⟨d3,t3,p3,i3⟩:=blockTrip L ω seedOps _ _ _ h2.pc (link .logsFinish) (by decide)
  rw [i2,eraseSeedTmp] at i3
  change vi d3=execute cp seedOps at i3
  have cd := cc.exec seedOps (by decide)
  have c3 : Clocks (vi d3) s bg ret := i3 ▸ cd
  obtain ⟨zero,pow⟩:=seedInit cp cc.one cc.zero
  have pow3 : d3.cpu.mem (powerReg true)=BitVec.ofNat w (2^0) := by change (vi d3).mem Reg.logPower=_;rw [i3];simpa using pow
  have lev3 : true=true → d3.cpu.mem Reg.logNow=BitVec.ofNat w 0 := by intro _;change (vi d3).mem Reg.logNow=_;rw [i3];simpa using zero
  have h4:=loop_run true L ω _ _ s (link .quota) sf 0 (Nat.zero_le _) d3 p3 pow3 c3.scale lev3 c3.one
  obtain ⟨t4,i4⟩:=loopTrip h4
  rw [i3] at i4
  let g:=((execute cp seedOps).write Reg.logPower (BitVec.ofNat w (2^Nat.clog 2 s))).write Reg.logNow (BitVec.ofNat w (Nat.clog 2 s))
  have cg : Clocks g s bg ret := (cd.set _ _ (by decide)).set _ _ (by decide)
  obtain ⟨d5,b5,bound,t5,p5,i5,early⟩:=finalPhase R cap slice loc L ω link _ g _ s bg ret h4.pc i4 cg fit
  have t:=((t1.then t2).then t3).then t4
  have all:=t.then t5
  have hpos : b5>0 := by
    by_contra! h
    have eq : b5=0 := by omega
    have eq2 := t5.reached;rw [eq] at eq2
    have pp: (bankRun L ω d3 (lenTick true*(Nat.clog 2 s-0)+3)).cpu.pc=loc .waitInput := by change _= _ at eq2; rw [←p5];exact congrArg (fun z : BankConfig w => z.cpu.pc) eq2
    have w0:= link .waitInput 0 (by change 0<13;decide)
    have w1:= link .quotaFinish 0 (by simp [block])
    rw [←pp,h4.pc] at w0
    change L[loc .quotaFinish+0]?=some (.core (.read 16)) at w0
    change L[loc .quotaFinish+0]?=some (.core (.add Reg.tmp Reg.logNow Reg.one)) at w1
    rw [w1] at w0;cases w0
  refine ⟨_,_,?_,all.cast rfl (by decide),p5,i5,?_⟩
  · change (14+1+(4*(Nat.clog 2 f-0)+3)+(16+1)+(5*(Nat.clog 2 s-0)+3)+b5)≤ _;omega
  · intro j hj
    by_cases hjt : j≤ (launchOps.length+1+(lenTick false*(Nat.clog 2 f-0)+3)+(seedOps.length+1)+(lenTick true*(Nat.clog 2 s-0)+3))
    · apply noEarly L ω u _ _ j hjt
      rw [t.reached];exact early 0 hpos
    · have eq : j=(launchOps.length+1+(lenTick false*(Nat.clog 2 f-0)+3)+(seedOps.length+1)+(lenTick true*(Nat.clog 2 s-0)+3))+(j-(launchOps.length+1+(lenTick false*(Nat.clog 2 f-0)+3)+(seedOps.length+1)+(lenTick true*(Nat.clog 2 s-0)+3))) := by omega
      rw [eq,runAdd,t.reached];apply early;omega
private theorem rotateCount {w} (a : Image w) (hz : a.mem Reg.zero=0) :
    (execute a rotateOps).mem Reg.frozenCount=a.mem Reg.openCount := by
  let first:=rotateOps.take 6
  have eq : rotateOps=first++[copy Reg.frozenCount Reg.openCount,clear Reg.openCount] := rfl
  have ko: (execute a first).mem Reg.openCount=a.mem Reg.openCount := keepReg _ _ _ (by decide)
  have kz: (execute a first).mem Reg.zero=0 := (keepReg _ _ _ (by decide)).trans hz
  rw [eq];unfold execute;rw [List.foldl_append];change (execute (execute a first) _).mem _=_
  simp [execute,execLine,clear,copy,Image.write,Reg.frozenCount,Reg.openCount,Reg.zero] at ko kz ⊢;simp_all

theorem solution (linked : LinkedProgramSpec) (R : Program) (cap slice w : ℕ) (ω : ℕ→BitVec w) (u : BankConfig w)
    (rotate : Bool) (f s : ℕ) (bg ret : Fin 3)
    (pc : u.cpu.pc=address R cap slice (if rotate then .rotate else .launch))
    (one : u.cpu.mem Reg.one=1) (zero : u.cpu.mem Reg.zero=0)
    (scale : u.cpu.mem Reg.scale=BitVec.ofNat w s) (background : u.cpu.mem Reg.background=BitVec.ofNat w bg.val)
    (retired : u.cpu.mem Reg.retired=BitVec.ofNat w ret.val)
    (frozen : u.cpu.mem (if rotate then Reg.openCount else Reg.frozenCount)=BitVec.ofNat w f)
    (fit : 2<2^(w-1)) (ff : 2^Nat.clog 2 f<2^(w-1)) (sf : 2^Nat.clog 2 s<2^(w-1)) :
    let L:=program R cap slice;let loc:=address R cap slice
    ∃ t≤400+R.length+5*(Nat.clog 2 f+Nat.clog 2 s),let d:=bankRun L ω u t
      d.cpu.pc=loc .waitInput ∧ d.cpu.input=u.cpu.input ∧ d.cpu.output=u.cpu.output ∧ d.cpu.coinPos=u.cpu.coinPos ∧
      LaunchImage.view d=LaunchImage.result R rotate (LaunchImage.view u) f s bg ret ∧
      (∀ j≤t,(bankRun L ω u j).cells.support.card≤u.cells.support.card+10) ∧
      (∀ j<t,¬BankCompleted L (bankRun L ω u j)) ∧ (BankCompleted L d ↔ u.cpu.input=[]) := by
  intro L loc
  have link: ∀ l,Linked L (loc l) (block R cap slice loc l) := (linked R cap slice).2
  have c : Clocks (vi u) s bg ret := ⟨one,zero,scale,background,retired⟩
  have seedSize : seededSnapshot.length≤335 := by decide
  have wrap (v : BankConfig w) (t : ℕ) (tr : Travel L ω u v t 10) (vp : v.cpu.pc=loc .waitInput)
      (vm : vi v=result R rotate (vi u) f s bg ret) (ht : t≤400+R.length+5*(Nat.clog 2 f+Nat.clog 2 s))
      (early : ∀j<t,¬BankCompleted L (bankRun L ω u j)) : ∃ t≤400+R.length+5*(Nat.clog 2 f+Nat.clog 2 s),
      let d:=bankRun L ω u t; d.cpu.pc=loc .waitInput ∧ d.cpu.input=u.cpu.input ∧ d.cpu.output=u.cpu.output ∧ d.cpu.coinPos=u.cpu.coinPos ∧
      vi d=result R rotate (vi u) f s bg ret ∧ (∀j≤t,(bankRun L ω u j).cells.support.card≤u.cells.support.card+10) ∧
      (∀j<t,¬BankCompleted L (bankRun L ω u j)) ∧ (BankCompleted L d ↔ u.cpu.input=[]) := by
    refine ⟨t,ht,?_⟩;dsimp only;rw [tr.reached]
    refine ⟨vp,tr.input,tr.output,tr.coins,vm,tr.space,early,fun h=>tr.input ▸ h.2,?_⟩
    intro nil;have waitCmd:=link .waitInput 0 (by change 0<13;decide)
    exact ⟨⟨16,by rw [vp];exact waitCmd⟩,tr.input.trans nil⟩
  cases rotate with
  | false =>
    obtain ⟨d,t,ht,tr,p,i,early⟩:=mainPhase R cap slice loc L ω link u (vi u) s f bg ret pc rfl c frozen ff sf fit
    exact wrap d t tr p i (by omega) early
  | true =>
    obtain ⟨v,tv,vp,vm⟩:=blockTrip L ω rotateOps _ _ u pc (link .rotate) (by decide)
    let a:=execute (vi u) rotateOps
    have ca : Clocks a s bg ret := c.exec rotateOps (by decide)
    obtain ⟨d,t,ht,tr,p,i,early⟩:=mainPhase R cap slice loc L ω link v a s f bg ret vp vm ca ((rotateCount _ zero).trans frozen) ff sf fit
    have pos : 0<t := by
      by_contra! h;have nz : t=0 := by omega
      have eq:=tr.reached;rw [nz] at eq;change v=d at eq
      have q0:=link .launch 0 (by change 0<15;decide);have q1:=link .waitInput 0 (by change 0<13;decide)
      have same:=vp.symm.trans (eq ▸ p);rw [same] at q0
      change L[loc .waitInput+0]?=some (copy Reg.baseLength 3) at q0
      change L[loc .waitInput+0]?=some (.core (.read 16)) at q1;rw [q1] at q0;cases q0
    apply wrap _ _ ((tv.then tr).cast rfl (by decide)) p i (by change 9+t≤_;omega)
    intro j hj;by_cases before : j≤rotateOps.length+1
    · apply noEarly L ω u _ _ j before;rw [tv.reached];exact early 0 pos
    · have eq : j=(rotateOps.length+1)+(j-(rotateOps.length+1)) := by omega
      rw [eq,runAdd,tv.reached];apply early;omega
